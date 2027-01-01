//! Inductive declarations, checked as Lean's `inductive.cpp` does:
//! parameters and universes of the types, nested occurrences eliminated
//! into auxiliary types, constructor types (parameters, universe of each
//! field, strict positivity, return type), then the computed facts (isRec,
//! isReflexive when the file carries it, numNested, K, large elimination)
//! against what the file says, and the recursors: each recursor type and each rule is compared
//! with the one Lean would generate.
//!
//! Nothing in the declaration record is trusted. The recursor type in the
//! file is walked as a value against the expected telescope, leaves compared
//! by definitional equality. A rule is compared by applying the file's
//! right-hand side to fresh variables (parameters, motives, minor premises,
//! fields) and checking the result against the expected minor premise
//! application; induction hypotheses are compared extensionally. Iota only
//! ever uses a rule fully applied, so this is the meaning that matters.
//!
//! Nested inductives: Lean replaces each occurrence `J Ds` (J an earlier
//! inductive type whose parameters Ds mention the block) by an auxiliary
//! type with copies of the constructors of J's mutual group, checks the
//! enlarged block, then turns the auxiliary types back into `J Ds` (their
//! recursors become `I.rec_1`, `I.rec_2`, ...). Here the auxiliary types are
//! never built: an auxiliary type *is* the triple (J, levels, Ds), its
//! constructors are J's at those parameters, and every check runs on the
//! enlarged block directly in that restored form.

use super::env::*;
use super::tc::*;

/// A type of the (enlarged) block.
#[derive(Clone)]
pub struct TInfo {
    /// The constant: the block's own type, or the nested J.
    row: u32,
    /// Its universe levels.
    llr: u32,
    /// Its parameter arguments: the block's parameters, or Ds.
    pargs: Vec<V>,
    nidx: u32,
    ctors: Vec<u32>,
    aux: bool,
}

pub struct Ind {
    types: Vec<TInfo>,
    /// Canonical names of the block's own types.
    canon: Vec<u32>,
    np: u32,
    params: Vec<V>,
    llr: u32,
    lvls: Vec<u32>,
    result: u32,
    unsafe_: bool,
    /// milestone 24s: canonical names of outParam, semiOutParam, optParam
    /// and autoParam (NONE when absent), for consume_type_annotations
    ann: [u32; 4],
    /// Renovation: the block's flags once checked (`None` in a 3.1 export).
    fl: Option<BlockFlags>,
    /// Nested: per type of the enlarged block, the variable standing for
    /// an auxiliary type applied to the parameters (Lean's `Jaux As`),
    /// NONE for the block's own types; empty without auxiliary types.
    marks: Vec<V>,
}

/// What the recursors of a flagged block follow (lean4#16595): large
/// elimination (else a motive into Prop and no rules) and K.
#[derive(Clone, Copy)]
struct BlockFlags {
    large: bool,
    k: bool,
}

/// Both Lean equalities compare let_nondep (kernel/expr_eq_fn.cpp).
/// Only replace_if_nested uses is_equal(..., true), including binder
/// names and info. Lean.Replay compares recursors with Expr.eqv.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum SxEq {
    Nested,
    Replay,
}

/// A syntactic closure, compared structurally: a term under an
/// environment of values and a level substitution, or a value read back as
/// the term it stands for (a variable as itself, a thunk as its term, a
/// neutral value as its head applied to its spine). Nothing is reduced.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sx {
    T(u32, u32, u32),
    V(V),
}

/// A constructor field as Lean's positivity check sees it: the nested
/// occurrences replaced before anything is reduced. `T`: a term under an
/// environment (`PEnv`) and a level substitution; `S`: a value that stands
/// for syntax (an argument of an auxiliary type, which Lean puts in with
/// `instantiate_pi_params`), read as the term it was made from.
#[derive(Clone, Copy)]
pub enum Cl {
    T(u32, PEnv, u32),
    S(V),
}

/// The environment of a `Cl::T`: a Gruszka environment of syntax (the
/// constructor's parameters, the auxiliary type's arguments, its fields)
/// under `ntop` entries this pass pushed itself (`pe` list from `top`):
/// arguments put in by a beta or zeta step, and variables of opened binders.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct PEnv {
    base: u32,
    top: u32,
    ntop: u32,
}

/// What `lean_head` found: a Pi at the head (as syntax), or the value.
enum Rh {
    Pi(u32, PEnv, u32),
    Val(V),
}

/// An entry pushed above the syntax: a closure put in by beta or zeta
/// (Lean's replacement ran on it before the step), or a value.
#[derive(Clone, Copy)]
pub enum Ent {
    Beta(Cl),
    Val(V),
}

/// Milestone 28: what the walks of one inductive block found, so that a
/// term shared many times in the block's types (MAIN is a DAG) is walked
/// once per environment: occurrence tests by (term, environment, depth) and
/// by value, the nested scan by (term, environment, levels, depth), and
/// the pairs found structurally equal. Ids are the block's (it runs in the
/// scratch arena); emptied at the start and end of every block.
pub struct IndMemo {
    occ: rustc_hash::FxHashMap<(u32, u32, u32), bool>,
    occv: rustc_hash::FxHashMap<u32, bool>,
    scan: rustc_hash::FxHashSet<(u32, u32, u32, u32)>,
    eq: rustc_hash::FxHashSet<(SxEq, Sx, Sx)>,
    /// memoizing (after `LIMIT` walk steps in the block: small blocks
    /// walk less than the tables cost)
    on: bool,
    /// steps walked unmemoized; u32::MAX: memo disabled
    n: u32,
    /// Lean's view of a nested block's fields: the entries pushed above
    /// syntax (entry, the entry below), variables that are occurrences of
    /// the enlarged block (an auxiliary type `Jaux As`, a binder abstracted
    /// with an occurrence inside), the abstracted binders, the Gruszka
    /// environments made for an environment, and which closures hold a
    /// nested occurrence
    pe: Vec<(Ent, u32)>,
    fvs: Vec<u32>,
    abs: Vec<(u32, Cl)>,
    genv: rustc_hash::FxHashMap<(u32, u32), u32>,
    site: rustc_hash::FxHashMap<(u32, u32, u32, u32, u32), bool>,
}
impl IndMemo {
    /// Milestone 37: bytes held (room included)
    pub fn held_bytes(&self) -> usize {
        self.occ.capacity() * 14 + self.occv.capacity() * 6 + self.scan.capacity() * 17
            + self.eq.capacity() * (std::mem::size_of::<(SxEq, Sx, Sx)>() + 1)
    }
}
/// release-da memoizes from the first step, so the gates (small blocks)
/// run the memoized walks too
const IND_MEMO_AFTER: u32 = if cfg!(debug_assertions) { 0 } else { 4096 };
impl Default for IndMemo {
    fn default() -> Self {
        IndMemo {
            occ: Default::default(),
            occv: Default::default(),
            scan: Default::default(),
            eq: Default::default(),
            on: false,
            n: u32::MAX,
            pe: Vec::new(),
            fvs: Vec::new(),
            abs: Vec::new(),
            genv: Default::default(),
            site: Default::default(),
        }
    }
}
impl IndMemo {
    #[inline(always)]
    fn use_memo(&mut self) -> bool {
        if !self.on && self.n < IND_MEMO_AFTER {
            self.n += 1;
            return false;
        }
        self.on = self.n != u32::MAX;
        self.on
    }
    fn clear(&mut self) {
        self.occ = Default::default();
        self.occv = Default::default();
        self.scan = Default::default();
        self.eq = Default::default();
        self.pe = Vec::new();
        self.fvs = Vec::new();
        self.abs = Vec::new();
        self.genv = Default::default();
        self.site = Default::default();
    }
}


/// The head of a closure that is not an application.
enum Atom {
    Const(u32, smallvec::SmallVec<[u32; 8]>),
    FVar(u32),
    Sort(u32),
    Lit(u32),
    /// a lambda or Pi term, its environment and level substitution
    Bind(u32, u32, u32),
    Proj(u32, u32, Sx),
    Let(u32, u32, u32),
    None,
}

const MAX_AUX: usize = 4096;

/// What a rule is compared under: the recursor type's parameter, motive and
/// minor binders (domain and environment) and variables, the recursors.
struct RuleCtx<'a> {
    doms: &'a [(u32, u32)],
    motives: &'a [V],
    minors: &'a [V],
    rec_rows: &'a [u32],
    rec_llr: u32,
}

impl Worker {
    fn same_name(&self, a: u32, b: u32) -> bool {
        self.env.canon(a) == self.env.canon(b)
    }

    /// Does term `t` (under `env`, `depth` binders deep) mention one of the
    /// inductive types? Bound variables pointing into `env` look at the
    /// values there (the term as Lean would see it, instantiated).
    fn occ_term(&mut self, t: u32, env: u32, depth: u32, set: &[u32]) -> R<bool> {
        self.tick()?;
        let k = self.tk(t);
        if matches!(k, BVAR | CONST) || !self.ind_memo.use_memo() {
            return self.occ_term_go(t, env, depth, set, k);
        }
        // a term that reads nothing of `env` is the same test at any depth
        let key = if self.trng(t) <= depth { (t, u32::MAX, 0) } else { (t, env, depth) };
        if let Some(&b) = self.ind_memo.occ.get(&key) {
            // release-da: a hit is the walk's own answer
            #[cfg(debug_assertions)]
            assert_eq!(self.occ_term_go(t, env, depth, set, k)?, b, "occurrence memo: another answer for term {t}");
            return Ok(b);
        }
        let b = self.occ_term_go(t, env, depth, set, k)?;
        self.ind_memo.occ.insert(key, b);
        Ok(b)
    }

    fn occ_term_go(&mut self, t: u32, env: u32, depth: u32, set: &[u32], k: u8) -> R<bool> {
        Ok(match k {
            BVAR => {
                let i = self.ta(t);
                if i >= depth {
                    let v = self.env_get(env, i - depth)?;
                    self.occ_val(v, set)?
                } else {
                    false
                }
            }
            CONST => set.contains(&self.env.canon(self.ta(t))),
            APP => self.occ_term(self.ta(t), env, depth, set)? || self.occ_term(self.tb(t), env, depth, set)?,
            LET => {
                let b = self.let_body(t);
                self.occ_term(self.ta(t), env, depth, set)?
                    || self.occ_term(self.tb(t), env, depth, set)?
                    || self.occ_term(b, env, depth + 1, set)?
            }
            PROJ => self.occ_term(self.ta(t), env, depth, set)?,
            k if is_lam(k) || is_pi(k) => {
                self.occ_term(self.ta(t), env, depth, set)? || self.occ_term(self.tb(t), env, depth + 1, set)?
            }
            _ => false,
        })
    }

    /// Lean's check_uniform_ind_occs: in constructor type `t` (a term with
    /// no loose bound variables), every occurrence of a type of the block,
    /// nested arguments included, is applied to the block's universe levels
    /// and to its parameters. The parameter arguments of a nested
    /// occurrence are not in its auxiliary type, so this is where a
    /// non-uniform one is caught.
    fn uniform_occs(&mut self, ind: &Ind, t: u32) -> R<()> {
        let np = ind.np as usize;
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![(t, 0u32)];
        let mut args = Vec::new();
        while let Some((t, off)) = stack.pop() {
            self.tick()?;
            if !seen.insert((t, off)) {
                continue;
            }
            args.clear();
            let mut f = t;
            while self.tk(f) == APP {
                args.push(self.tb(f));
                f = self.ta(f);
            }
            if self.tk(f) == CONST && ind.canon.contains(&self.env.canon(self.ta(f))) && args.len() <= np {
                args.reverse();
                let mut ok = args.len() == np && off as usize >= np && self.ll_get(f) == &ind.lvls[..];
                for (i, &a) in args.iter().enumerate() {
                    ok = ok && self.tk(a) == BVAR && self.ta(a) == off - 1 - i as u32;
                }
                if !ok {
                    return reject(format!(
                        "invalid occurrence of datatype '{}' being declared: it must be applied to the parameters and universe levels of the mutual declaration",
                        self.env.name_str(self.ta(f))
                    ));
                }
                continue;
            }
            // an over-applied occurrence: its parameter application is a
            // subterm, checked when visited, and its indices are searched
            match self.tk(t) {
                APP => {
                    stack.push((self.ta(t), off));
                    stack.push((self.tb(t), off));
                }
                LET => {
                    stack.push((self.ta(t), off));
                    stack.push((self.tb(t), off));
                    stack.push((self.let_body(t), off + 1));
                }
                PROJ => stack.push((self.ta(t), off)),
                k if is_lam(k) || is_pi(k) => {
                    stack.push((self.ta(t), off));
                    stack.push((self.tb(t), off + 1));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Whether constructor type `t` (no loose bound variables) names the
    /// block's constructors or recursors (`refs`), and does so only in the
    /// parameter arguments of nested occurrences. Lean puts auxiliary types
    /// in place of those occurrences before it checks the type, and checks
    /// their arguments once the whole block is declared.
    fn refs_only_in_nested_args(&mut self, ind: &Ind, refs: &[u32], t: u32) -> R<bool> {
        let mut found = false;
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![(t, 0u32, false)];
        while let Some((t, depth, inside)) = stack.pop() {
            self.tick()?;
            if !seen.insert((t, depth, inside)) {
                continue;
            }
            match self.tk(t) {
                CONST => {
                    if refs.contains(&self.env.canon(self.ta(t))) {
                        if !inside {
                            return Ok(false);
                        }
                        found = true;
                    }
                }
                APP => {
                    if !inside {
                        let mut args = Vec::new();
                        let mut f = t;
                        while self.tk(f) == APP {
                            args.push(self.tb(f));
                            f = self.ta(f);
                        }
                        args.reverse();
                        if self.tk(f) == CONST {
                            if let Some((jnp, _)) = self.foreign_ind(ind, self.env.row(self.ta(f))) {
                                if args.len() >= jnp {
                                    let mut nested = false;
                                    for &a in &args[..jnp] {
                                        if self.occ_term(a, EMPTY, depth, &ind.canon)? {
                                            nested = true;
                                        }
                                    }
                                    if nested {
                                        for (i, &a) in args.iter().enumerate() {
                                            stack.push((a, depth, i < jnp));
                                        }
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    stack.push((self.ta(t), depth, inside));
                    stack.push((self.tb(t), depth, inside));
                }
                LET => {
                    stack.push((self.ta(t), depth, inside));
                    stack.push((self.tb(t), depth, inside));
                    stack.push((self.let_body(t), depth + 1, inside));
                }
                PROJ => {
                    // a projection reads the constructor
                    if ind.canon.contains(&self.env.canon(self.proj_name(t))) {
                        if !inside {
                            return Ok(false);
                        }
                        found = true;
                    }
                    stack.push((self.ta(t), depth, inside));
                }
                k if is_lam(k) || is_pi(k) => {
                    stack.push((self.ta(t), depth, inside));
                    stack.push((self.tb(t), depth + 1, inside));
                }
                _ => {}
            }
        }
        Ok(found)
    }

    /// Does `t` (under `env`, `depth` binders deep) mention one of `refs`
    /// outside the nested occurrences in it? Lean checks an auxiliary
    /// constructor's type with auxiliary types in place of its nested
    /// occurrences, before the block's constructors and recursors exist.
    fn refs_outside_nested(&mut self, ind: &Ind, refs: &[u32], t: u32, env: u32, depth: u32) -> R<bool> {
        self.tick()?;
        let mut args = Vec::new();
        let mut f = t;
        while self.tk(f) == APP {
            args.push(self.tb(f));
            f = self.ta(f);
        }
        args.reverse();
        if !args.is_empty() {
            let head = match self.tk(f) {
                CONST => {
                    let r = self.env.row(self.ta(f));
                    self.foreign_ind(ind, r).map(|(jnp, _)| (jnp, Vec::new()))
                }
                BVAR if self.ta(f) >= depth => {
                    let v = self.env_get(env, self.ta(f) - depth)?;
                    match self.val_app_head(v)? {
                        Some((r, _, hargs)) => self.foreign_ind(ind, r).map(|(jnp, _)| (jnp, hargs)),
                        None => None,
                    }
                }
                _ => None,
            };
            if let Some((jnp, hargs)) = head {
                if hargs.len() + args.len() >= jnp {
                    let nh = hargs.len().min(jnp);
                    let mut nested = false;
                    for &a in &hargs[..nh] {
                        nested = nested || self.occ_val(a, &ind.canon)?;
                    }
                    for &a in &args[..jnp - nh] {
                        nested = nested || self.occ_term(a, env, depth, &ind.canon)?;
                    }
                    if nested {
                        // replaced by an auxiliary type; its indices stay
                        for &a in &hargs[nh..] {
                            if self.refs_outside_nested_val(ind, refs, a)? {
                                return Ok(true);
                            }
                        }
                        for &a in &args[jnp - nh..] {
                            if self.refs_outside_nested(ind, refs, a, env, depth)? {
                                return Ok(true);
                            }
                        }
                        return Ok(false);
                    }
                }
            }
        }
        Ok(match self.tk(t) {
            BVAR => {
                let i = self.ta(t);
                if i >= depth {
                    let v = self.env_get(env, i - depth)?;
                    self.refs_outside_nested_val(ind, refs, v)?
                } else {
                    false
                }
            }
            CONST => refs.contains(&self.env.canon(self.ta(t))),
            APP => {
                self.refs_outside_nested(ind, refs, self.ta(t), env, depth)?
                    || self.refs_outside_nested(ind, refs, self.tb(t), env, depth)?
            }
            LET => {
                let b = self.let_body(t);
                self.refs_outside_nested(ind, refs, self.ta(t), env, depth)?
                    || self.refs_outside_nested(ind, refs, self.tb(t), env, depth)?
                    || self.refs_outside_nested(ind, refs, b, env, depth + 1)?
            }
            PROJ => ind.canon.contains(&self.env.canon(self.proj_name(t))) || self.refs_outside_nested(ind, refs, self.ta(t), env, depth)?,
            k if is_lam(k) || is_pi(k) => {
                self.refs_outside_nested(ind, refs, self.ta(t), env, depth)?
                    || self.refs_outside_nested(ind, refs, self.tb(t), env, depth + 1)?
            }
            _ => false,
        })
    }

    fn refs_outside_nested_val(&mut self, ind: &Ind, refs: &[u32], v: V) -> R<bool> {
        self.tick()?;
        match self.val(v) {
            Val::Thunk { term, env, .. } | Val::Clo { term, env, .. } | Val::CloI { term, env, .. } => {
                self.refs_outside_nested(ind, refs, term, env, 0)
            }
            Val::Neu { head, spine } => {
                let sp: Vec<u32> = self.spine(spine).iter().copied().collect();
                match head {
                    Head::Const(r, _) => {
                        if sp.iter().all(|&e| e & 0x8000_0000 == 0) {
                            if let Some((jnp, _)) = self.foreign_ind(ind, r) {
                                if sp.len() >= jnp {
                                    let mut nested = false;
                                    for &a in &sp[..jnp] {
                                        nested = nested || self.occ_val(a, &ind.canon)?;
                                    }
                                    if nested {
                                        for &a in &sp[jnp..] {
                                            if self.refs_outside_nested_val(ind, refs, a)? {
                                                return Ok(true);
                                            }
                                        }
                                        return Ok(false);
                                    }
                                }
                            }
                        }
                        if refs.contains(&self.canon_of_row(r)) {
                            return Ok(true);
                        }
                    }
                    Head::Stuck(x) => {
                        if self.refs_outside_nested_val(ind, refs, x)? {
                            return Ok(true);
                        }
                    }
                    Head::FVar(_) => {}
                }
                for e in sp {
                    if e & 0x8000_0000 == 0 && self.refs_outside_nested_val(ind, refs, e)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Val::Sort(_) | Val::Lit(_) => Ok(false),
        }
    }

    fn occ_val(&mut self, v: V, set: &[u32]) -> R<bool> {
        if !self.ind_memo.use_memo() {
            return self.occ_val_go(v, set);
        }
        if let Some(&b) = self.ind_memo.occv.get(&v) {
            #[cfg(debug_assertions)]
            assert_eq!(self.occ_val_go(v, set)?, b, "occurrence memo: another answer for value {v}");
            return Ok(b);
        }
        let b = self.occ_val_go(v, set)?;
        self.ind_memo.occv.insert(v, b);
        Ok(b)
    }

    fn occ_val_go(&mut self, v: V, set: &[u32]) -> R<bool> {
        // milestone 42: stuck heads and spines recurse here without a term
        // step: the tick measures the stack
        self.tick()?;
        match self.val(v) {
            Val::Thunk { term, env, .. } | Val::Clo { term, env, .. } | Val::CloI { term, env, .. } => self.occ_term(term, env, 0, set),
            Val::Sort(_) | Val::Lit(_) => Ok(false),
            Val::Neu { head, spine } => {
                match head {
                    Head::Const(r, _) => {
                        if set.contains(&self.canon_of_row(r)) {
                            return Ok(true);
                        }
                    }
                    Head::Stuck(x) => {
                        if self.occ_val(x, set)? {
                            return Ok(true);
                        }
                    }
                    Head::FVar(i) => {
                        // an auxiliary type or an abstracted binder holding one
                        if self.ind_memo.fvs.contains(&i) {
                            return Ok(true);
                        }
                    }
                }
                for e in self.spine(spine) {
                    if e & 0x8000_0000 == 0 && self.occ_val(e, set)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }

    /// Is the value a Pi, syntactically (following bound variables through
    /// environments, never evaluating)?
    fn syn_pi_val(&self, mut v: V) -> bool {
        loop {
            match self.val(v) {
                Val::Thunk { term, env, .. } if self.tk(term) == BVAR => match self.env_get(env, self.ta(term)) {
                    Ok(w) => v = w,
                    Err(_) => return false,
                },
                Val::Clo { term, .. } | Val::CloI { term, .. } | Val::Thunk { term, .. } => return is_pi(self.tk(term)),
                _ => return false,
            }
        }
    }

    /// The free variable a value is, syntactically (following bound
    /// variables through environments, never evaluating).
    fn as_fvar(&self, mut v: V) -> Option<u32> {
        loop {
            match self.val(v) {
                Val::Neu { head: Head::FVar(i), spine: EMPTY } => return Some(i),
                Val::Thunk { term, env, .. } if self.tk(term) == BVAR => {
                    v = self.env_get(env, self.ta(term)).ok()?;
                }
                _ => return None,
            }
        }
    }

    /// `T pargs indices` with `T` a type of the enlarged block and no type
    /// of the block in the indices. Returns the type's index. `aux`: an
    /// auxiliary type may be the application `J Ds is` (else only the
    /// block's own types, as in Lean's view where an auxiliary type is a
    /// variable of its own).
    fn valid_ind_app_val(&mut self, ind: &Ind, v: V, aux: bool) -> R<Option<usize>> {
        let Some((row, llr, spine)) = self.const_head(v) else { return Ok(None) };
        let Some(args) = self.app_args(spine) else { return Ok(None) };
        'types: for j in 0..ind.types.len() {
            let ti = &ind.types[j];
            if (ti.aux && !aux) || ti.row != row || args.len() != ti.pargs.len() + ti.nidx as usize {
                continue;
            }
            if self.ll_get(llr) != self.ll_get(ti.llr) {
                continue;
            }
            let ti = ti.clone();
            for i in 0..ti.pargs.len() {
                if ti.aux {
                    // Identify the auxiliary type before comparing any
                    // exported induction hypothesis with its motive.
                    if !self.sx_same(Sx::V(args[i]), Sx::V(ti.pargs[i]))? {
                        continue 'types;
                    }
                } else {
                    let p = self.as_fvar(ti.pargs[i]);
                    if p.is_none() || self.as_fvar(args[i]) != p {
                        continue 'types;
                    }
                }
            }
            for &a in &args[ti.pargs.len()..] {
                if self.occ_val(a, &ind.canon)? {
                    return Ok(None);
                }
            }
            return Ok(Some(j));
        }
        Ok(None)
    }

    /// Lean's `is_valid_ind_app` on a constructor's return type (a term):
    /// `t` under `depth` binders, params are binders 0..np.
    fn valid_ind_app_term(&mut self, ind: &Ind, t: u32, depth: u32, idx: usize, env: u32) -> R<bool> {
        let mut args = Vec::new();
        let mut f = t;
        while self.tk(f) == APP {
            args.push(self.tb(f));
            f = self.ta(f);
        }
        args.reverse();
        if self.tk(f) != CONST || self.env.canon(self.ta(f)) != ind.canon[idx] {
            return Ok(false);
        }
        if self.ll_get(f) != &ind.lvls[..] {
            return Ok(false);
        }
        if args.len() != ind.np as usize + ind.types[idx].nidx as usize {
            return Ok(false);
        }
        for i in 0..ind.np as usize {
            let a = args[i];
            if self.tk(a) != BVAR || self.ta(a) != depth - 1 - i as u32 {
                return Ok(false);
            }
        }
        for &a in &args[ind.np as usize..] {
            if self.occ_term(a, env, 0, &ind.canon)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn positivity(&mut self, ind: &Ind, t: V) -> R<()> {
        let t = self.whnf(t)?;
        if !self.occ_val(t, &ind.canon)? {
            return Ok(());
        }
        if self.is_pi_val(t) {
            let d = self.bind_dom(t)?;
            if self.occ_val(d, &ind.canon)? {
                return reject("non-positive occurrence of the inductive type in a constructor argument");
            }
            let x = self.fresh(d)?;
            let b = self.bind_body(t, x)?;
            return self.positivity(ind, b);
        }
        if self.valid_ind_app_val(ind, t, true)?.is_some() {
            return Ok(());
        }
        reject("invalid occurrence of the inductive type in a constructor argument")
    }

    /// Lean's `is_rec_argument`: the type's telescope ends in a valid
    /// inductive application. Returns its index, the fresh variables and the
    /// final application.
    fn rec_argument(&mut self, ind: &Ind, ty: V) -> R<Option<(usize, Vec<V>, V)>> {
        let mut t = self.whnf(ty)?;
        let mut xs = Vec::new();
        while self.is_pi_val(t) {
            let d = self.bind_dom(t)?;
            let x = self.fresh(d)?;
            xs.push(x);
            let b = self.bind_body(t, x)?;
            t = self.whnf(b)?;
        }
        Ok(self.valid_ind_app_val(ind, t, true)?.map(|j| (j, xs, t)))
    }

    // ---- Lean's view of a nested block's fields. elim_nested_inductive
    // replaces every nested occurrence `J Ds is` in the syntax of the
    // constructor types (the auxiliary constructors' with J's parameters
    // put in by instantiate_pi_params) by `Jaux As is` before
    // check_positivity and is_rec_argument whnf anything; an occurrence a
    // reduction reveals (`(fun x => L x) T`, a definition unfolding to
    // `L x`) stays `J Ds`, whose head is no type of the block: rejected.
    // Here the replaced field is made as a value: `Jaux As` is a variable of
    // its own (`marks`), the rest the field's syntax, the beta and zeta
    // steps at its head taken on the syntax (an argument put in is no part
    // of an occurrence's syntax), a binder with an occurrence inside an
    // argument a variable standing for it (`abs`), opened when a reduction
    // brings it to the head.

    fn pe_push(&mut self, e: PEnv, x: Ent) -> PEnv {
        self.ind_memo.pe.push((x, e.top));
        PEnv { base: e.base, top: self.ind_memo.pe.len() as u32 - 1, ntop: e.ntop + 1 }
    }

    /// Entry `i` of `e`: one pushed above the syntax, or (Err) a value of
    /// the syntax below.
    fn pe_get(&self, e: PEnv, i: u32) -> R<Result<Ent, V>> {
        if i < e.ntop {
            let mut k = e.top;
            for _ in 0..i {
                k = self.ind_memo.pe[k as usize].1;
            }
            Ok(Ok(self.ind_memo.pe[k as usize].0))
        } else {
            Ok(Err(self.env_get(e.base, i - e.ntop)?))
        }
    }

    /// The Gruszka environment for `e`, its closures made plain values.
    fn genv(&mut self, e: PEnv) -> R<u32> {
        if e.ntop == 0 {
            return Ok(e.base);
        }
        if let Some(&g) = self.ind_memo.genv.get(&(e.base, e.top)) {
            return Ok(g);
        }
        self.tick()?;
        let (x, below) = self.ind_memo.pe[e.top as usize];
        let g0 = self.genv(PEnv { base: e.base, top: below, ntop: e.ntop - 1 })?;
        let v = match x {
            Ent::Val(v) => v,
            Ent::Beta(c) => self.cl_plain(c)?,
        };
        let g = self.push_env(v, g0);
        self.ind_memo.genv.insert((e.base, e.top), g);
        Ok(g)
    }

    /// The closure as a value, nothing replaced (for a closure without a
    /// nested occurrence, or where only the mention of the block counts).
    fn cl_plain(&mut self, c: Cl) -> R<V> {
        match c {
            Cl::T(t, e, ls) => {
                let g = self.genv(e)?;
                self.thunk(t, g, ls)
            }
            Cl::S(v) => Ok(v),
        }
    }

    /// The auxiliary type that `J ps...` (J at row `jrow`, levels `jllr`)
    /// is: equal parameters as terms, as Lean looks the occurrence up.
    fn aux_of(&mut self, ind: &Ind, jrow: u32, jllr: u32, ps: &[V]) -> R<Option<usize>> {
        for j in 0..ind.types.len() {
            let ti = &ind.types[j];
            if !ti.aux || ti.row != jrow || ti.pargs.len() != ps.len() || self.ll_get(ti.llr) != self.ll_get(jllr) {
                continue;
            }
            let pargs = ti.pargs.clone();
            let mut same = true;
            for i in 0..ps.len() {
                if !self.sx_same(Sx::V(ps[i]), Sx::V(pargs[i]))? {
                    same = false;
                    break;
                }
            }
            if same {
                return Ok(Some(j));
            }
        }
        Ok(None)
    }

    /// The application of term `f`, a constant or a variable, to `args`
    /// (under `e`, `depth` binders deep) is a nested occurrence: J an
    /// inductive type declared before, its parameters mentioning the block
    /// in the syntax (through the auxiliary types' arguments, not through
    /// what a beta step put in). A parameter is what it stands for (`F A`
    /// with `F := List` and `A := T` is `List T`), as in `scan_nested`; a
    /// variable a beta or zeta step bound is no syntax, and no occurrence.
    /// Returns the auxiliary type, how many of `args` are its parameters,
    /// and the indices the variable's value holds.
    fn site_t(&mut self, ind: &Ind, f: u32, args: &[u32], e: PEnv, ls: u32, depth: u32) -> R<Option<(usize, usize, Vec<V>)>> {
        let (jrow, jllr, mut held) = match self.tk(f) {
            CONST => (self.env.row(self.ta(f)), self.lsub_ll(f, ls), Vec::new()),
            BVAR if self.ta(f) >= depth + e.ntop => {
                let v = self.env_get(e.base, self.ta(f) - depth - e.ntop)?;
                match self.val_app_head(v)? {
                    Some(x) => x,
                    None => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let Some((jnp, _)) = self.foreign_ind(ind, jrow) else { return Ok(None) };
        if held.len() + args.len() < jnp {
            return Ok(None);
        }
        let idx = held.split_off(held.len().min(jnp));
        let k = jnp - held.len();
        let mut nested = false;
        for &a in &held {
            nested = nested || self.occ_val(a, &ind.canon)?;
        }
        for &a in &args[..k] {
            nested = nested || self.occ_term(a, e.base, depth + e.ntop, &ind.canon)?;
        }
        if !nested {
            return Ok(None);
        }
        // the parameters read nothing bound below the occurrence (the scan
        // rejected that), so the binders stand for anything
        let mut g = self.genv(e)?;
        if depth > 0 {
            let dummy = self.intern(Val::Sort(super::level::ZERO))?;
            for _ in 0..depth {
                g = self.push_env(dummy, g);
            }
        }
        let mut ps = held;
        for &a in &args[..k] {
            ps.push(self.thunk(a, g, ls)?);
        }
        match self.aux_of(ind, jrow, jllr, &ps)? {
            Some(j) => Ok(Some((j, k, idx))),
            None => decline("nested occurrence without its auxiliary type"),
        }
    }

    /// `site_t` for a value standing for syntax: `J sp...`.
    fn site_s(&mut self, ind: &Ind, r: u32, l: u32, sp: &[V]) -> R<Option<usize>> {
        if ind.canon.contains(&self.canon_of_row(r)) {
            return Ok(None);
        }
        let CKind::Induct { nparams: jnp, .. } = &self.ci(r).kind else { return Ok(None) };
        let jnp = *jnp as usize;
        if sp.len() < jnp {
            return Ok(None);
        }
        let mut nested = false;
        for &a in &sp[..jnp] {
            if self.occ_val(a, &ind.canon)? {
                nested = true;
                break;
            }
        }
        if !nested {
            return Ok(None);
        }
        match self.aux_of(ind, r, l, &sp[..jnp])? {
            Some(j) => Ok(Some(j)),
            None => decline("nested occurrence without its auxiliary type"),
        }
    }

    /// Does the closure (`depth` binders deep) hold a nested occurrence?
    fn has_site(&mut self, ind: &Ind, c: Cl, depth: u32) -> R<bool> {
        self.tick()?;
        let key = match c {
            Cl::T(t, e, ls) => {
                if matches!(self.tk(t), SORT | CONST | NAT | STR | BYTES) {
                    return Ok(false);
                }
                (t, e.base, e.top, ls, depth)
            }
            Cl::S(v) => (v, u32::MAX - 1, 0, 0, 0),
        };
        if let Some(&b) = self.ind_memo.site.get(&key) {
            return Ok(b);
        }
        let b = self.has_site_go(ind, c, depth)?;
        self.ind_memo.site.insert(key, b);
        Ok(b)
    }

    fn has_site_go(&mut self, ind: &Ind, c: Cl, depth: u32) -> R<bool> {
        match c {
            Cl::S(v) => match self.val(v) {
                Val::Thunk { term, env, ls } | Val::Clo { term, env, ls } => {
                    self.has_site(ind, Cl::T(term, PEnv { base: env, top: NONE, ntop: 0 }, ls), 0)
                }
                Val::Neu { head, spine } => {
                    let Some(sp) = self.app_args(spine) else { return Ok(false) };
                    let sp = sp.to_vec();
                    match head {
                        Head::Const(r, l) => {
                            if self.site_s(ind, r, l, &sp)?.is_some() {
                                return Ok(true);
                            }
                        }
                        Head::Stuck(x) => {
                            if self.has_site(ind, Cl::S(x), 0)? {
                                return Ok(true);
                            }
                        }
                        Head::FVar(_) => {}
                    }
                    for a in sp {
                        if self.has_site(ind, Cl::S(a), 0)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                _ => Ok(false),
            },
            Cl::T(t, e, ls) => match self.tk(t) {
                APP => {
                    let mut args = Vec::new();
                    let mut f = t;
                    while self.tk(f) == APP {
                        args.push(self.tb(f));
                        f = self.ta(f);
                    }
                    args.reverse();
                    if self.site_t(ind, f, &args, e, ls, depth)?.is_some() || self.has_site(ind, Cl::T(f, e, ls), depth)? {
                        return Ok(true);
                    }
                    for a in args {
                        if self.has_site(ind, Cl::T(a, e, ls), depth)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                BVAR => {
                    let i = self.ta(t);
                    if i < depth {
                        return Ok(false);
                    }
                    match self.pe_get(e, i - depth)? {
                        Ok(Ent::Beta(c2)) => self.has_site(ind, c2, 0),
                        Ok(Ent::Val(_)) => Ok(false),
                        Err(v) => self.has_site(ind, Cl::S(v), 0),
                    }
                }
                LET => {
                    let b = self.let_body(t);
                    Ok(self.has_site(ind, Cl::T(self.ta(t), e, ls), depth)?
                        || self.has_site(ind, Cl::T(self.tb(t), e, ls), depth)?
                        || self.has_site(ind, Cl::T(b, e, ls), depth + 1)?)
                }
                PROJ => self.has_site(ind, Cl::T(self.ta(t), e, ls), depth),
                k if is_lam(k) || is_pi(k) => Ok(self.has_site(ind, Cl::T(self.ta(t), e, ls), depth)?
                    || self.has_site(ind, Cl::T(self.tb(t), e, ls), depth + 1)?),
                _ => Ok(false),
            },
        }
    }

    /// `Jaux As` (block type `j`) applied to `idx`.
    fn mark_app(&mut self, ind: &Ind, j: usize, idx: &[V]) -> R<V> {
        self.mk_app(ind.marks[j], idx)
    }

    /// The marked auxiliary type of variable `i`, if it is one.
    fn mark_of(&self, ind: &Ind, i: u32) -> Option<usize> {
        ind.marks.iter().position(|&m| m != NONE && matches!(self.val(m), Val::Neu { head: Head::FVar(k), .. } if k == i))
    }

    /// The abstracted binder variable `i` stands for, if it is one.
    fn abs_of(&self, i: u32) -> Option<Cl> {
        self.ind_memo.abs.iter().find(|&&(k, _)| k == i).map(|&(_, c)| c)
    }

    /// `Jaux As is` is a valid occurrence (Lean's is_valid_ind_app on an
    /// auxiliary type): all indices given, none mentioning the block.
    fn mark_ok(&mut self, ind: &Ind, j: usize, spine: u32) -> R<bool> {
        let Some(args) = self.app_args(spine) else { return Ok(false) };
        if args.len() != ind.types[j].nidx as usize {
            return Ok(false);
        }
        for a in args.to_vec() {
            if self.occ_val(a, &ind.canon)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A closure argument as its replaced value. Lean reduces the head of
    /// the field, never an argument: an occurrence the steps taken here drop
    /// (`p (let x := List T; Nat)`) is still in Lean's, so the argument then
    /// stays the closure.
    fn r_arg(&mut self, ind: &Ind, a: Ent) -> R<V> {
        match a {
            Ent::Val(v) => Ok(v),
            Ent::Beta(c) => {
                if self.has_site(ind, c, 0)? {
                    match self.lean_head(ind, c, Vec::new(), false)? {
                        Rh::Val(v) if self.occ_val(v, &ind.canon)? => return Ok(v),
                        Rh::Val(_) => {}
                        Rh::Pi(..) => unreachable!(),
                    }
                }
                self.cl_plain(c)
            }
        }
    }

    /// `h` applied to the pending arguments (the last pushed first).
    fn rh_apply(&mut self, ind: &Ind, h: V, pend: Vec<Ent>) -> R<Rh> {
        if pend.is_empty() {
            return Ok(Rh::Val(h));
        }
        let mut args = Vec::with_capacity(pend.len());
        for &a in pend.iter().rev() {
            args.push(self.r_arg(ind, a)?);
        }
        Ok(Rh::Val(self.mk_app(h, &args)?))
    }

    /// The replaced value of closure `c` applied to `pend` (the last pushed
    /// applied first), beta and zeta steps at the head taken on the
    /// syntax; with `stop_pi`, a Pi at the head is returned as syntax.
    fn lean_head(&mut self, ind: &Ind, mut c: Cl, mut pend: Vec<Ent>, stop_pi: bool) -> R<Rh> {
        loop {
            self.tick()?;
            match c {
                Cl::S(v) => match self.val(v) {
                    Val::Thunk { term, env, ls } | Val::Clo { term, env, ls } => {
                        c = Cl::T(term, PEnv { base: env, top: NONE, ntop: 0 }, ls);
                    }
                    Val::Neu { head, spine } => {
                        let Some(sp) = self.app_args(spine) else { return self.rh_apply(ind, v, pend) };
                        let sp = sp.to_vec();
                        if let Head::Const(r, l) = head {
                            if let Some(j) = self.site_s(ind, r, l, &sp)? {
                                let jnp = ind.types[j].pargs.len();
                                let m = self.mark_app(ind, j, &sp[jnp..])?;
                                return self.rh_apply(ind, m, pend);
                            }
                        }
                        let mut any = false;
                        if !matches!(head, Head::Stuck(_)) {
                            for &a in &sp {
                                if self.has_site(ind, Cl::S(a), 0)? {
                                    any = true;
                                    break;
                                }
                            }
                        }
                        if !any {
                            return self.rh_apply(ind, v, pend);
                        }
                        let h = self.intern(Val::Neu { head, spine: EMPTY })?;
                        for &a in sp.iter().rev() {
                            pend.push(Ent::Beta(Cl::S(a)));
                        }
                        return self.rh_apply(ind, h, pend);
                    }
                    _ => return self.rh_apply(ind, v, pend),
                },
                Cl::T(t, e, ls) => match self.tk(t) {
                    APP => {
                        let mut args = Vec::new();
                        let mut f = t;
                        while self.tk(f) == APP {
                            args.push(self.tb(f));
                            f = self.ta(f);
                        }
                        args.reverse();
                        if let Some((j, k, mut idx)) = self.site_t(ind, f, &args, e, ls, 0)? {
                            // the indices as they are (Lean's replacement
                            // does not enter the occurrence it replaced)
                            let g = self.genv(e)?;
                            for &a in &args[k..] {
                                idx.push(self.thunk(a, g, ls)?);
                            }
                            let m = self.mark_app(ind, j, &idx)?;
                            return self.rh_apply(ind, m, pend);
                        }
                        for &a in args.iter().rev() {
                            pend.push(Ent::Beta(Cl::T(a, e, ls)));
                        }
                        c = Cl::T(f, e, ls);
                    }
                    BVAR => match self.pe_get(e, self.ta(t))? {
                        Ok(Ent::Beta(c2)) => c = c2,
                        Ok(Ent::Val(v)) => return self.rh_apply(ind, v, pend),
                        Err(v) => c = Cl::S(v),
                    },
                    LET => {
                        let b = self.let_body(t);
                        let e2 = self.pe_push(e, Ent::Beta(Cl::T(self.tb(t), e, ls)));
                        c = Cl::T(b, e2, ls);
                    }
                    k if is_lam(k) && !pend.is_empty() => {
                        let a = pend.pop().unwrap();
                        let e2 = self.pe_push(e, a);
                        c = Cl::T(self.tb(t), e2, ls);
                    }
                    k if is_pi(k) && !pend.is_empty() => {
                        return reject("invalid occurrence of the inductive type in a constructor argument");
                    }
                    k if is_pi(k) && stop_pi => return Ok(Rh::Pi(t, e, ls)),
                    k if is_lam(k) || is_pi(k) => {
                        let v = if self.has_site(ind, c, 0)? {
                            let dummy = self.intern(Val::Sort(super::level::ZERO))?;
                            let y = self.fresh(dummy)?;
                            let Val::Neu { head: Head::FVar(i), .. } = self.val(y) else { unreachable!() };
                            self.ind_memo.abs.push((i, c));
                            self.ind_memo.fvs.push(i);
                            y
                        } else {
                            self.cl_plain(c)?
                        };
                        return self.rh_apply(ind, v, pend);
                    }
                    PROJ => {
                        let s = match self.lean_head(ind, Cl::T(self.ta(t), e, ls), Vec::new(), false)? {
                            Rh::Val(s) => s,
                            Rh::Pi(..) => unreachable!(),
                        };
                        let p = self.proj_val(s, self.tb(t), self.proj_name(t))?;
                        return self.rh_apply(ind, p, pend);
                    }
                    _ => {
                        let v = self.cl_plain(c)?;
                        return self.rh_apply(ind, v, pend);
                    }
                },
            }
        }
    }

    /// Lean's check_positivity on the replaced field `c` applied to `pend`.
    fn lean_pos(&mut self, ind: &Ind, c: Cl, pend: Vec<Ent>) -> R<()> {
        if pend.is_empty() {
            let v = self.cl_plain(c)?;
            if !self.occ_val(v, &ind.canon)? {
                return Ok(());
            }
        }
        match self.lean_head(ind, c, pend, true)? {
            Rh::Pi(t, e, ls) => {
                let dv = self.cl_plain(Cl::T(self.ta(t), e, ls))?;
                if self.occ_val(dv, &ind.canon)? {
                    return reject("non-positive occurrence of the inductive type in a constructor argument");
                }
                let x = self.fresh(dv)?;
                let e2 = self.pe_push(e, Ent::Val(x));
                self.lean_pos(ind, Cl::T(self.tb(t), e2, ls), Vec::new())
            }
            Rh::Val(v) => self.value_pos(ind, v),
        }
    }

    /// check_positivity on a replaced value.
    fn value_pos(&mut self, ind: &Ind, v: V) -> R<()> {
        let t = self.whnf(v)?;
        if !self.occ_val(t, &ind.canon)? {
            return Ok(());
        }
        if self.is_pi_val(t) {
            let d = self.bind_dom(t)?;
            if self.occ_val(d, &ind.canon)? {
                return reject("non-positive occurrence of the inductive type in a constructor argument");
            }
            let x = self.fresh(d)?;
            let b = self.bind_body(t, x)?;
            return self.value_pos(ind, b);
        }
        if let Val::Neu { head: Head::FVar(i), spine } = self.val(t) {
            if let Some(c) = self.abs_of(i) {
                if let Some(pend) = self.abs_pend(c, spine)? {
                    return self.lean_pos(ind, c, pend);
                }
            } else if let Some(j) = self.mark_of(ind, i) {
                if self.mark_ok(ind, j, spine)? {
                    return Ok(());
                }
            }
        } else if self.valid_ind_app_val(ind, t, false)?.is_some() {
            return Ok(());
        }
        if self.waits_for_abs(t)? {
            return decline("a nested occurrence under a lambda that a reduction applies");
        }
        reject("invalid occurrence of the inductive type in a constructor argument")
    }

    /// Is `t`, which is stuck, waiting for an abstracted binder (through
    /// recursors waiting on recursors)? Lean has the lambda there and goes
    /// on. Rule K compares types instead: any abstracted binder counts.
    fn waits_for_abs(&mut self, mut t: V) -> R<bool> {
        if self.ind_memo.abs.is_empty() {
            return Ok(false);
        }
        loop {
            self.tick()?;
            let Val::Neu { head, spine } = self.val(t) else { return Ok(false) };
            let major = match head {
                Head::FVar(i) => return Ok(self.abs_of(i).is_some()),
                Head::Stuck(x) => Some(x),
                Head::Const(r, _) => {
                    let i = match self.ci(r).kind {
                        CKind::Rec { k: true, .. } => {
                            let abs: Vec<u32> = self.ind_memo.abs.iter().map(|&(i, _)| i).collect();
                            return Ok(self.mentions_fvr(t, &|i| abs.contains(&i), &mut (1 << 16)) != Some(false));
                        }
                        CKind::Rec { nparams, nindices, nmotives, nminors, .. } => nparams + nmotives + nminors + nindices,
                        CKind::Quot { kind: 2 } => 5,
                        _ => return Ok(false),
                    };
                    self.spine(spine).get(i as usize).copied()
                }
            };
            let Some(x) = major else { return Ok(false) };
            t = self.whnf(x)?;
        }
    }

    /// An abstracted binder brought to the head applied to `spine`: the
    /// arguments to apply it to, None when it is not a function applied
    /// or a type alone.
    fn abs_pend(&mut self, c: Cl, spine: u32) -> R<Option<Vec<Ent>>> {
        let Some(args) = self.app_args(spine) else { return Ok(None) };
        let pi = match c {
            Cl::T(t, ..) => is_pi(self.tk(t)),
            Cl::S(_) => false,
        };
        if args.is_empty() != pi {
            return Ok(None);
        }
        Ok(Some(args.iter().rev().map(|&a| Ent::Val(a)).collect()))
    }

    /// Lean's is_rec_argument on the replaced field `c` applied to `pend`.
    fn lean_rec(&mut self, ind: &Ind, c: Cl, pend: Vec<Ent>) -> R<bool> {
        match self.lean_head(ind, c, pend, true)? {
            Rh::Pi(t, e, ls) => {
                let dv = self.cl_plain(Cl::T(self.ta(t), e, ls))?;
                let x = self.fresh(dv)?;
                let e2 = self.pe_push(e, Ent::Val(x));
                self.lean_rec(ind, Cl::T(self.tb(t), e2, ls), Vec::new())
            }
            Rh::Val(v) => {
                let mut t = self.whnf(v)?;
                while self.is_pi_val(t) {
                    let d = self.bind_dom(t)?;
                    let x = self.fresh(d)?;
                    let b = self.bind_body(t, x)?;
                    t = self.whnf(b)?;
                }
                if let Val::Neu { head: Head::FVar(i), spine } = self.val(t) {
                    if let Some(c) = self.abs_of(i) {
                        if let Some(pend) = self.abs_pend(c, spine)? {
                            return self.lean_rec(ind, c, pend);
                        }
                    } else if let Some(j) = self.mark_of(ind, i) {
                        return self.mark_ok(ind, j, spine);
                    }
                    return Ok(false);
                }
                Ok(self.valid_ind_app_val(ind, t, false)?.is_some())
            }
        }
    }

    /// Lean's is_rec_argument on a field's domain `dom` (under `e`, `ls`).
    fn is_rec_field(&mut self, ind: &Ind, dom: u32, e: u32, ls: u32) -> R<bool> {
        if ind.marks.is_empty() {
            let stated = self.thunk(dom, e, ls)?;
            return Ok(self.rec_argument(ind, stated)?.is_some());
        }
        self.lean_rec(ind, Cl::T(dom, PEnv { base: e, top: NONE, ntop: 0 }, ls), Vec::new())
    }

    /// Level substitution for a row of block type `j` (its own type or a
    /// constructor): identity for the block's own, J's levels for auxiliary.
    fn ls_for(&mut self, ind: &Ind, j: usize, row: u32) -> u32 {
        if ind.types[j].aux { self.mk_ls(row, ind.types[j].llr) } else { 0 }
    }

    /// The type of block type `row` (type `j`) with its parameter binders
    /// opened at type `j`'s parameter arguments, binders found after whnf
    /// (as the type was checked).
    fn open_params_val(&mut self, ind: &Ind, j: usize, row: u32) -> R<V> {
        let ls = self.ls_for(ind, j, row);
        let mut v = self.eval(self.ci(row).ty, EMPTY, ls)?;
        for &p in &ind.types[j].pargs.clone() {
            let w = self.whnf(v)?;
            if !self.is_pi_val(w) {
                return reject("inductive: too few parameter binders");
            }
            v = self.bind_body(w, p)?;
        }
        Ok(v)
    }

    /// Opens the parameter binders of `row`'s type with type `j`'s
    /// parameter arguments. Returns (rest of the term, env, ls).
    fn open_params(&mut self, ind: &Ind, j: usize, row: u32) -> R<(u32, u32, u32)> {
        let ls = self.ls_for(ind, j, row);
        let mut t = self.ci(row).ty;
        let mut e = EMPTY;
        for &p in &ind.types[j].pargs.clone() {
            if !is_pi(self.tk(t)) {
                return reject("inductive: too few parameter binders");
            }
            e = self.push_env(p, e);
            t = self.tb(t);
        }
        Ok((t, e, ls))
    }

    /// Finds nested occurrences in `t` (top-down, as Lean's `replace`),
    /// adding auxiliary types to the block.
    fn scan_nested(&mut self, ind: &mut Ind, t: u32, env: u32, ls: u32, depth: u32, dummy: V) -> R<()> {
        self.tick()?;
        // the same closure scanned again finds the same occurrences, whose
        // auxiliary types are there already (nested_found returns at an
        // equal one)
        if self.tk(t) != BVAR && self.ind_memo.use_memo() {
            let key = if self.trng(t) <= depth { (t, u32::MAX, ls, 0) } else { (t, env, ls, depth) };
            if !self.ind_memo.scan.insert(key) {
                // release-da: scanned again, it finds nothing new
                #[cfg(debug_assertions)]
                {
                    let n0 = ind.types.len();
                    self.scan_nested_go(ind, t, env, ls, depth, dummy)?;
                    assert_eq!(ind.types.len(), n0, "nested scan memo: a revisit finds a new occurrence");
                }
                return Ok(());
            }
        }
        self.scan_nested_go(ind, t, env, ls, depth, dummy)
    }

    fn scan_nested_go(&mut self, ind: &mut Ind, t: u32, env: u32, ls: u32, depth: u32, dummy: V) -> R<()> {
        let mut args = Vec::new();
        let mut f = t;
        while self.tk(f) == APP {
            args.push(self.tb(f));
            f = self.ta(f);
        }
        args.reverse();
        if !args.is_empty() && self.tk(f) == CONST {
            let jrow = self.env.row(self.ta(f));
            if jrow != NONE && self.visible(jrow) && !ind.canon.contains(&self.canon_of_row(jrow)) {
                if let CKind::Induct { nparams: jnp, all: jall, .. } = &self.ci(jrow).kind {
                    let jnp = *jnp as usize;
                    let jall = jall.clone();
                    if args.len() >= jnp {
                        let mut nested = false;
                        for &a in &args[..jnp] {
                            if self.occ_term(a, env, depth, &ind.canon)? {
                                nested = true;
                            }
                        }
                        if nested {
                            return self.nested_found(ind, f, &args[..jnp], env, ls, depth, dummy, jrow, &jall);
                        }
                    }
                }
            }
        }
        // a parameter at the head of an application: Lean sees the
        // application of what the parameter stands for (`F A` with `F :=
        // Fam` and `A := T` is `Fam T`)
        if !args.is_empty() && self.tk(f) == BVAR && self.ta(f) >= depth {
            let v = self.env_get(env, self.ta(f) - depth)?;
            if let Some((jrow, jllr, hargs)) = self.val_app_head(v)? {
                if let Some((jnp, jall)) = self.foreign_ind(ind, jrow) {
                    if hargs.len() + args.len() >= jnp {
                        let nh = hargs.len().min(jnp);
                        let no = jnp - nh;
                        let mut nested = false;
                        for &a in &hargs[..nh] {
                            if self.occ_val(a, &ind.canon)? {
                                nested = true;
                            }
                        }
                        for &a in &args[..no] {
                            if self.occ_term(a, env, depth, &ind.canon)? {
                                nested = true;
                            }
                        }
                        if nested {
                            for &a in &args[..no] {
                                for d in 0..depth {
                                    if self.uses_var(a, d) {
                                        return reject(format!(
                                            "invalid nested inductive datatype '{}', nested inductive datatypes parameters cannot contain local variables",
                                            self.env.name_str(self.env.consts.name(jrow))
                                        ));
                                    }
                                }
                            }
                            let mut e = env;
                            for _ in 0..depth {
                                e = self.push_env(dummy, e);
                            }
                            let mut ds = hargs[..nh].to_vec();
                            for &a in &args[..no] {
                                ds.push(self.thunk(a, e, ls)?);
                            }
                            return self.nested_found_ds(ind, ds, jllr, jrow, &jall);
                        }
                    }
                }
            }
        }
        let k = self.tk(t);
        match k {
            // a parameter of an auxiliary type stands for its argument (Lean
            // scans the constructor types with the parameters put in): the
            // argument is scanned where the variable stands
            BVAR => {
                let i = self.ta(t);
                if i >= depth {
                    let v = self.env_get(env, i - depth)?;
                    return self.scan_nested_val(ind, v, dummy);
                }
                Ok(())
            }
            APP => {
                self.scan_nested(ind, self.ta(t), env, ls, depth, dummy)?;
                self.scan_nested(ind, self.tb(t), env, ls, depth, dummy)
            }
            LET => {
                let b = self.let_body(t);
                self.scan_nested(ind, self.ta(t), env, ls, depth, dummy)?;
                self.scan_nested(ind, self.tb(t), env, ls, depth, dummy)?;
                self.scan_nested(ind, b, env, ls, depth + 1, dummy)
            }
            PROJ => self.scan_nested(ind, self.ta(t), env, ls, depth, dummy),
            k if is_lam(k) || is_pi(k) => {
                self.scan_nested(ind, self.ta(t), env, ls, depth, dummy)?;
                self.scan_nested(ind, self.tb(t), env, ls, depth + 1, dummy)
            }
            _ => Ok(()),
        }
    }

    /// An inductive type outside the block, which a nested occurrence can
    /// name: its number of parameters and its mutual group.
    fn foreign_ind(&self, ind: &Ind, jrow: u32) -> Option<(usize, Vec<u32>)> {
        if jrow == NONE || !self.visible(jrow) || ind.canon.contains(&self.canon_of_row(jrow)) {
            return None;
        }
        match &self.ci(jrow).kind {
            CKind::Induct { nparams, all, .. } => Some((*nparams as usize, all.to_vec())),
            _ => None,
        }
    }

    /// The constant at the head of the application a value stands for, its
    /// levels and its arguments (a parameter's argument as Lean puts it in,
    /// syntactically, never evaluated); None when the head is not a
    /// constant.
    fn val_app_head(&mut self, v: V) -> R<Option<(u32, u32, Vec<V>)>> {
        self.tick()?;
        match self.val(v) {
            Val::Neu { head: Head::Const(r, l), spine } => {
                let sp: Vec<u32> = self.spine(spine).iter().copied().collect();
                if sp.iter().any(|&e| e & 0x8000_0000 != 0) {
                    return Ok(None);
                }
                Ok(Some((r, l, sp)))
            }
            Val::Thunk { term, env, ls } => {
                let mut targs = Vec::new();
                let mut h = term;
                while self.tk(h) == APP {
                    targs.push(self.tb(h));
                    h = self.ta(h);
                }
                targs.reverse();
                let mut out = match self.tk(h) {
                    CONST => {
                        let r = self.env.row(self.ta(h));
                        if r == NONE {
                            return Ok(None);
                        }
                        (r, self.lsub_ll(h, ls), Vec::new())
                    }
                    BVAR => {
                        let w = self.env_get(env, self.ta(h))?;
                        match self.val_app_head(w)? {
                            Some(x) => x,
                            None => return Ok(None),
                        }
                    }
                    _ => return Ok(None),
                };
                for a in targs {
                    out.2.push(self.thunk(a, env, ls)?);
                }
                Ok(Some(out))
            }
            _ => Ok(None),
        }
    }

    /// `scan_nested` on a value a parameter of an auxiliary type stands for
    /// (Lean scans the constructor types with the nested arguments put in):
    /// a closure is scanned as its term, a Pi argument included, and an
    /// applied constant as the application it is.
    fn scan_nested_val(&mut self, ind: &mut Ind, v: V, dummy: V) -> R<()> {
        self.tick()?;
        match self.val(v) {
            Val::Thunk { term, env, ls } | Val::Clo { term, env, ls } | Val::CloI { term, env, ls } => {
                self.scan_nested(ind, term, env, ls, 0, dummy)
            }
            Val::Neu { head, spine } => {
                let sp: Vec<u32> = self.spine(spine).iter().copied().collect();
                let plain = sp.iter().all(|&e| e & 0x8000_0000 == 0);
                if let Head::Const(r, l) = head {
                    if let (true, Some((jnp, jall))) = (plain, self.foreign_ind(ind, r)) {
                        if sp.len() >= jnp {
                            let mut nested = false;
                            for &a in &sp[..jnp] {
                                if self.occ_val(a, &ind.canon)? {
                                    nested = true;
                                }
                            }
                            if nested {
                                return self.nested_found_ds(ind, sp[..jnp].to_vec(), l, r, &jall);
                            }
                        }
                    }
                }
                if let Head::Stuck(x) = head {
                    self.scan_nested_val(ind, x, dummy)?;
                }
                for e in sp {
                    if e & 0x8000_0000 == 0 {
                        self.scan_nested_val(ind, e, dummy)?;
                    }
                }
                Ok(())
            }
            Val::Sort(_) | Val::Lit(_) => Ok(()),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn nested_found(
        &mut self,
        ind: &mut Ind,
        f: u32,
        pargs: &[u32],
        env: u32,
        ls: u32,
        depth: u32,
        dummy: V,
        jrow: u32,
        jall: &[u32],
    ) -> R<()> {
        for &a in pargs {
            for d in 0..depth {
                if self.uses_var(a, d) {
                    return reject(format!(
                        "invalid nested inductive datatype '{}', nested inductive datatypes parameters cannot contain local variables",
                        self.env.name_str(self.env.consts.name(jrow))
                    ));
                }
            }
        }
        let mut e = env;
        for _ in 0..depth {
            e = self.push_env(dummy, e);
        }
        let mut ds = Vec::new();
        for &a in pargs {
            ds.push(self.thunk(a, e, ls)?);
        }
        let jllr = self.lsub_ll(f, ls);
        self.nested_found_ds(ind, ds, jllr, jrow, jall)
    }

    /// An occurrence of inductive type `jrow` (levels `jllr`) at parameter
    /// arguments `ds`: its auxiliary types, unless an equal occurrence has
    /// them already.
    fn nested_found_ds(&mut self, ind: &mut Ind, ds: Vec<V>, jllr: u32, jrow: u32, jall: &[u32]) -> R<()> {
        // an equal occurrence already has its auxiliary type
        for j in 0..ind.types.len() {
            let ti = &ind.types[j];
            if !ti.aux || ti.row != jrow || self.ll_get(ti.llr) != self.ll_get(jllr) {
                continue;
            }
            let ti = ti.clone();
            let mut same = true;
            // Lean's replace_if_nested compares the parameter syntax exactly.
            for i in 0..ds.len() {
                if !self.sx_same(Sx::V(ds[i]), Sx::V(ti.pargs[i]))? {
                    same = false;
                    break;
                }
            }
            if same {
                return Ok(());
            }
        }
        // the whole mutual group of J, in its order
        for &m in jall {
            let mrow = self.env.row(m);
            if mrow == NONE || !self.visible(mrow) {
                return reject("invalid nested inductive datatype, ill-formed declaration");
            }
            let CKind::Induct { nparams, nindices, ctors, .. } = &self.ci(mrow).kind else {
                return reject("invalid nested inductive datatype, ill-formed declaration");
            };
            if *nparams as usize != ds.len() {
                return reject("invalid nested inductive datatype, ill-formed declaration");
            }
            let crows: Vec<u32> = ctors.iter().map(|&c| self.env.row(c)).collect();
            if crows.contains(&NONE) {
                return reject("invalid nested inductive datatype, ill-formed declaration");
            }
            ind.types.push(TInfo { row: mrow, llr: jllr, pargs: ds.clone(), nidx: *nindices, ctors: crows, aux: true });
            if ind.types.len() > MAX_AUX {
                return decline("too many auxiliary types for a nested inductive");
            }
        }
        Ok(())
    }

    pub fn check_inductive(&mut self, d: u32) -> R<()> {
        self.ind_memo.clear();
        self.ind_memo.on = false;
        self.ind_memo.n = 0;
        let r = self.check_inductive_in(d);
        self.ind_memo.clear();
        self.ind_memo.on = false;
        self.ind_memo.n = u32::MAX;
        r
    }

    fn check_inductive_in(&mut self, d: u32) -> R<()> {
        let env = self.env;
        let (first, n) = env.decl_rows[d as usize];
        let rows: Vec<u32> = (first..first + n).collect();
        let types: Vec<u32> = rows.iter().copied().filter(|&r| self.env.consts.group(r) == 0).collect();
        let ctors: Vec<u32> = rows.iter().copied().filter(|&r| self.env.consts.group(r) == 1).collect();
        let recs: Vec<u32> = rows.iter().copied().filter(|&r| self.env.consts.group(r) == 2).collect();
        if types.is_empty() {
            return reject("inductive declaration without types");
        }
        let t0 = &self.ci(types[0]);
        let CKind::Induct { nparams: np, unsafe_, .. } = t0.kind else { unreachable!() };
        self.setup_decl(types[0], if unsafe_ { 1 } else { 0 });
        let lparams: Vec<u32> = t0.lparams.iter().map(|&x| env.canon(x)).collect();
        let canon: Vec<u32> = types.iter().map(|&r| self.canon_of_row(r)).collect();

        // ---- structural facts of the record
        let same_lp = |c: &ConstInfo| -> bool {
            c.lparams.len() == lparams.len() && c.lparams.iter().zip(lparams.iter()).all(|(&a, &b)| env.canon(a) == b)
        };
        let mut nidx = Vec::new();
        let mut ctor_order: Vec<u32> = Vec::new();
        let mut nnested_claim = Vec::new();
        for &r in &types {
            let c = &self.ci(r);
            let CKind::Induct { nparams, nindices, all, ctors: cs, nnested, unsafe_: u2, .. } = &c.kind else {
                unreachable!()
            };
            nnested_claim.push(*nnested);
            if *nparams != np || *u2 != unsafe_ || !same_lp(c) {
                return reject("types of a mutual block disagree on parameters, universes or safety");
            }
            if all.len() != canon.len() || all.iter().zip(canon.iter()).any(|(&a, &b)| env.canon(a) != b) {
                return reject("inductive type: wrong `all` list");
            }
            nidx.push(*nindices);
            for &cn in cs.iter() {
                let cr = env.row(cn);
                if cr == NONE || self.env.consts.decl(cr) != d || self.env.consts.group(cr) != 1 {
                    return reject("inductive type lists a constructor that is not in its declaration");
                }
                if ctor_order.contains(&cr) {
                    return reject("constructor listed twice");
                }
                ctor_order.push(cr);
            }
        }
        if ctor_order.len() != ctors.len() {
            return reject("constructor not listed by its inductive type");
        }
        let mut tinfos = Vec::new();
        for (ti, &r) in types.iter().enumerate() {
            let CKind::Induct { ctors: cs, .. } = &self.ci(r).kind else { unreachable!() };
            let mut crows = Vec::new();
            for (ci, &cn) in cs.iter().enumerate() {
                let cr = env.row(cn);
                let c = &self.ci(cr);
                let CKind::Ctor { induct, cidx, nparams, unsafe_: u2, .. } = c.kind else { unreachable!() };
                if env.canon(induct) != canon[ti] || cidx as usize != ci || nparams != np || u2 != unsafe_ || !same_lp(c) {
                    return reject("constructor facts (inductive, index, parameters, universes, safety) are wrong");
                }
                crows.push(cr);
            }
            tinfos.push(crows);
        }

        // ---- the types
        let lvls: Vec<u32> = lparams.iter().map(|&p| self.lv.param(p)).collect();
        let llr = self.ll_intern(&lvls);
        let ann = [
            self.find_name(&["outParam"]),
            self.find_name(&["semiOutParam"]),
            self.find_name(&["optParam"]),
            self.find_name(&["autoParam"]),
        ];
        let mut ind = Ind { types: vec![], canon: canon.clone(), np, params: vec![], llr, lvls, result: 0, unsafe_, ann, fl: None, marks: vec![] };
        // renovation: the flags of lean4export 3.2, one set per type (a file
        // has them on every inductive type or on none, env.rs)
        let tflags: Option<Vec<IndFlags>> = types.iter().map(|&r| self.ind_flags(r)).collect();
        let impred = tflags.as_ref().map(|f| f[0].is_impredicative);
        let mut param_tys: Vec<V> = Vec::new();
        for (j, &r) in types.iter().enumerate() {
            let ty = self.ci(r).ty;
            self.check_type(ty)?;
            // milestone 24s: Lean's elim_nested_inductive takes the first
            // type's parameters syntactically (get_params: a Pi binder each,
            // no whnf) before check_inductive_types walks the types with
            // whnf; `id (∀ α, Sort 1)` with one parameter is rejected there
            if j == 0 {
                let mut t = ty;
                for _ in 0..np {
                    if !is_pi(self.tk(t)) {
                        return reject("invalid inductive datatype declaration, incorrect number of parameters");
                    }
                    t = self.tb(t);
                }
            }
            // the binders are found after whnf, one at a time (Lean's
            // check_inductive_types, Pestka's walkType): a type such as
            // `Presieve X`, a definition of a Pi, has its indices there
            let mut v = self.eval(ty, EMPTY, 0)?;
            for i in 0..np as usize {
                let w = self.whnf(v)?;
                if !self.is_pi_val(w) {
                    return reject("number of parameters mismatch in inductive type");
                }
                let dv = self.bind_dom(w)?;
                if j == 0 {
                    let x = self.fresh(dv)?;
                    ind.params.push(x);
                    param_tys.push(dv);
                } else if !self.defeq(dv, param_tys[i])? {
                    return reject("parameters of all inductive types must match");
                }
                v = self.bind_body(w, ind.params[i])?;
            }
            let mut k = 0;
            let mut w = self.whnf(v)?;
            while self.is_pi_val(w) {
                let dv = self.bind_dom(w)?;
                let x = self.fresh(dv)?;
                let b = self.bind_body(w, x)?;
                w = self.whnf(b)?;
                k += 1;
            }
            if k != nidx[j] {
                return reject("wrong number of indices");
            }
            let l = self.sort_of(w, "inductive type result")?;
            if j == 0 {
                ind.result = l;
            } else if !self.lv_equiv(l, ind.result)? {
                return reject("mutually inductive types must live in the same universe");
            }
        }
        // renovation (Lean's check_inductive_types): an impredicative type
        // lives in Prop for every universe; the types of a block agree on
        // isImpredicative and on hasLargeElim
        if let Some(fs) = &tflags {
            if fs[0].is_impredicative && !self.lv.zeroish(ind.result) {
                return reject("inductive datatype marked as impredicative must always live in Prop");
            }
            if fs.iter().any(|f| f.is_impredicative != fs[0].is_impredicative) {
                return reject("mutually defined inductive types must all have the same impredicativity tag");
            }
            if fs.iter().any(|f| f.has_large_elim != fs[0].has_large_elim) {
                return reject("mutually defined inductive types must all have the same large elimination tag");
            }
        }
        for (j, &r) in types.iter().enumerate() {
            ind.types.push(TInfo {
                row: r,
                llr,
                pargs: ind.params.clone(),
                nidx: nidx[j],
                ctors: tinfos[j].clone(),
                aux: false,
            });
        }

        for &cr in &ctor_order {
            self.uniform_occs(&ind, self.ci(cr).ty)?;
        }

        // ---- constructor types (the block's types visible now)
        // A constructor using the block's constructors or recursors only
        // in nested arguments (`Phantom T T.base`) is checked with them
        // declared: Lean before 4.38 checks it with auxiliary types in place
        // of those occurrences, and the arguments once the block exists.
        // Lean 4.38, whose exports have the flags, checks the arguments
        // before. Such constructors come last: what is inferred with the
        // block's constructors visible stays in the caches. What remains
        // reads them in the nested arguments too; where Lean has no such
        // constants yet, refs_outside_nested rejects.
        let refs: Vec<u32> = ctors.iter().chain(recs.iter()).map(|&r| self.canon_of_row(r)).collect();
        let mut late: Vec<u32> = Vec::new();
        self.self_vis = 1;
        for &cr in &ctor_order {
            let ty = self.ci(cr).ty;
            if tflags.is_none() && self.refs_only_in_nested_args(&ind, &refs, ty)? {
                late.push(ty);
            } else {
                self.check_type(ty)?;
            }
        }
        for ty in late {
            self.self_vis = 3;
            self.check_type(ty)?;
        }

        // ---- nested occurrences: auxiliary types, until none is new
        let dummy = self.mk(Val::Sort(super::level::ZERO))?;
        let mut q = 0;
        while q < ind.types.len() {
            for c in ind.types[q].ctors.clone() {
                let n0 = ind.types.len();
                let (t, e, ls) = self.open_params(&ind, q, c)?;
                self.scan_nested(&mut ind, t, e, ls, 0, dummy)?;
                // Lean binds an auxiliary type's parameters with the binder
                // types of the constructor where it was made (lctx.mk_pi(As,
                // ..)); an auxiliary type made from an auxiliary constructor
                // has the ones of the constructor that made that one
                if ind.types.len() > n0 && !ind.types[q].aux {
                    let mut p = self.ci(c).ty;
                    for i in 0..np {
                        if !is_pi(self.tk(p)) {
                            break;
                        }
                        if self.occ_term(self.ta(p), EMPTY, i, &canon)? {
                            return reject(format!(
                                "invalid nested inductive datatype: a parameter's type in '{}' mentions the types being declared",
                                self.env.name_str(self.env.consts.name(c))
                            ));
                        }
                        p = self.tb(p);
                    }
                }
            }
            q += 1;
        }
        let naux = (ind.types.len() - types.len()) as u32;
        if nnested_claim.iter().any(|&x| x != naux) {
            return reject("numNested does not match the nested occurrences");
        }
        // auxiliary types live in the block's universe
        for j in types.len()..ind.types.len() {
            let row = ind.types[j].row;
            // Lean's add_inductive checks the type of every type of the
            // enlarged block before the block exists: `J As` with the nested
            // arguments put into J's index binders and sort must not mention
            // the block (`Fam T : T → Type` for `Fam (A : Type) : A → Type`),
            // or Lean meets an unknown constant
            let (t, e, _) = self.open_params(&ind, j, row)?;
            if self.occ_term(t, e, 0, &canon)? {
                return reject(format!(
                    "invalid nested inductive datatype '{}': the type of its auxiliary type mentions the types being declared",
                    self.env.name_str(self.env.consts.name(row))
                ));
            }
            // its constructors and recursors are not declared there either
            // (with no occurrence of the block, nothing is nested)
            if self.refs_outside_nested(&ind, &refs, t, e, 0)? {
                return reject(format!(
                    "invalid nested inductive datatype '{}': the type of its auxiliary type names a constructor or recursor being declared",
                    self.env.name_str(self.env.consts.name(row))
                ));
            }
            for c in ind.types[j].ctors.clone() {
                let (t, e, _) = self.open_params(&ind, j, c)?;
                if self.refs_outside_nested(&ind, &refs, t, e, 0)? {
                    return reject(format!(
                        "invalid nested inductive datatype: auxiliary constructor '{}' names a constructor or recursor being declared",
                        self.env.name_str(self.env.consts.name(c))
                    ));
                }
            }
            let mut v = self.open_params_val(&ind, j, row)?;
            for _ in 0..ind.types[j].nidx {
                let w = self.whnf(v)?;
                if !self.is_pi_val(w) {
                    return reject("nested occurrence: index binders");
                }
                let dv = self.bind_dom(w)?;
                let x = self.fresh(dv)?;
                v = self.bind_body(w, x)?;
            }
            let l = self.sort_of(v, "nested type result")?;
            if !self.lv_equiv(l, ind.result)? {
                return reject("nested occurrence: the nested type must live in the block's universe");
            }
        }

        // Lean's `Jaux As` for each auxiliary type: a variable of J's type
        // at the nested arguments, an occurrence of the block
        if ind.types.len() > types.len() {
            let mut marks = Vec::with_capacity(ind.types.len());
            for j in 0..ind.types.len() {
                if !ind.types[j].aux {
                    marks.push(NONE);
                    continue;
                }
                let ty = self.open_params_val(&ind, j, ind.types[j].row)?;
                let m = self.fresh(ty)?;
                let Val::Neu { head: Head::FVar(i), .. } = self.val(m) else { unreachable!() };
                self.ind_memo.fvs.push(i);
                marks.push(m);
            }
            ind.marks = marks;
        }

        // ---- constructors of the enlarged block
        let mut is_rec = false;
        let mut is_reflexive = false;
        for ti in 0..ind.types.len() {
            let aux = ind.types[ti].aux;
            for c in ind.types[ti].ctors.clone() {
                let cname = self.env.consts.name(c);
                let ls = self.ls_for(&ind, ti, c);
                let mut t = self.ci(c).ty;
                let mut e = EMPTY;
                let mut i = 0u32;
                let npj = ind.types[ti].pargs.len() as u32;
                while is_pi(self.tk(t)) {
                    let dom = self.ta(t);
                    if (!aux || i >= npj) && self.occ_term(dom, e, 0, &canon)? {
                        // Lean's is_rec looks at every binder domain
                        is_rec = true;
                        // Lean's is_reflexive asks whether the domain is a
                        // Pi, syntactically, in the auxiliary constructor's
                        // type, where the container's parameters are
                        // replaced by the nested arguments: a domain that is
                        // a parameter is a Pi when its argument is one
                        let pi_dom = if aux && self.tk(dom) == BVAR {
                            let v = self.env_get(e, self.ta(dom))?;
                            self.syn_pi_val(v)
                        } else {
                            is_pi(self.tk(dom))
                        };
                        if pi_dom {
                            is_reflexive = true;
                        }
                    }
                    let dv = self.thunk(dom, e, ls)?;
                    if i < npj {
                        if !aux && !self.defeq(dv, param_tys[i as usize])? {
                            return reject(format!(
                                "argument {} of constructor {} does not match the inductive type's parameters",
                                i + 1,
                                env.name_str(cname)
                            ));
                        }
                        e = self.push_env(ind.types[ti].pargs[i as usize], e);
                    } else {
                        let s = self.infer(dom, e, ls, !aux)?;
                        let sl = self.sort_of(s, "constructor field")?;
                        // with the flags a field may be bigger only in an
                        // impredicative type (lean4#16595); without them, in
                        // every type that lives in Prop
                        let fits = match impred {
                            Some(imp) => imp || self.lv_geq(ind.result, sl)?,
                            None => self.lv_geq(ind.result, sl)? || self.lv.zeroish(ind.result),
                        };
                        if !fits {
                            return reject(format!(
                                "universe level of field {} of {} is too big for the inductive type",
                                i + 1,
                                env.name_str(cname)
                            ));
                        }
                        if !unsafe_ {
                            if ind.marks.is_empty() {
                                self.positivity(&ind, dv)?;
                            } else {
                                self.lean_pos(&ind, Cl::T(dom, PEnv { base: e, top: NONE, ntop: 0 }, ls), Vec::new())?;
                            }
                        }
                        let x = self.fresh(dv)?;
                        e = self.push_env(x, e);
                    }
                    t = self.tb(t);
                    i += 1;
                }
                if i < npj {
                    return reject("constructor has fewer binders than parameters");
                }
                if aux {
                    // Lean checks `Jaux As is` like the block's own return
                    // types: no index mentions the block. `refl : Is A A`
                    // nested at `A := T` would make T an index of a type T
                    // is made from, and prove False
                    let mut f = t;
                    for _ in 0..ind.types[ti].nidx {
                        if self.tk(f) != APP || self.occ_term(self.tb(f), e, 0, &canon)? {
                            return reject(format!("invalid return type for constructor {} in a nested occurrence", env.name_str(cname)));
                        }
                        f = self.ta(f);
                    }
                } else {
                    if !self.valid_ind_app_term(&ind, t, i, ti, e)? {
                        return reject(format!("invalid return type for constructor {}", env.name_str(cname)));
                    }
                    let CKind::Ctor { nfields, .. } = self.ci(c).kind else { unreachable!() };
                    if i - np != nfields {
                        return reject(format!("wrong number of fields for constructor {}", env.name_str(cname)));
                    }
                }
            }
        }
        for &r in &types {
            let CKind::Induct { is_rec: ir, is_reflexive: rf, .. } = self.ci(r).kind else { unreachable!() };
            if ir != is_rec || rf.is_some_and(|rf| rf != is_reflexive) {
                return reject("isRec / isReflexive do not match the declaration");
            }
        }
        if let Some(fs) = &tflags {
            ind.fl = Some(self.check_flags(&ind, fs, is_rec)?);
        }

        // ---- recursors (types and constructors visible)
        self.self_vis = 2;
        self.check_recursors(&ind, types.len(), &param_tys, &recs)
    }

    /// Renovation (lean4#16595: init_projs_eta, init_K_target,
    /// check_large_elim): each flag of the enlarged block is allowed, or the
    /// block is rejected. An auxiliary type of a nested occurrence `J Ds`
    /// takes isK and hasProjections from J, never hasEta, and the block's
    /// isImpredicative and hasLargeElim (Lean's elim_nested_inductive).
    fn check_flags(&mut self, ind: &Ind, fs: &[IndFlags], is_rec: bool) -> R<BlockFlags> {
        let nreal = fs.len();
        let nt = ind.types.len();
        let impred = fs[0].is_impredicative;
        let large = fs[0].has_large_elim;
        let mut ks = Vec::with_capacity(nt);
        let mut eta0 = false;
        for j in 0..nt {
            let (k, projs, eta) = if j < nreal {
                (fs[j].is_k, fs[j].has_projections, fs[j].has_eta)
            } else {
                match self.ind_flags(ind.types[j].row) {
                    Some(f) => (f.is_k, f.has_projections, false),
                    None => return reject("nested occurrence of an inductive type without the flags of lean4export 3.2"),
                }
            };
            ks.push(k);
            if !projs {
                if eta {
                    return reject("Type cannot have eta with no projections");
                }
                continue;
            }
            if ind.types[j].ctors.len() != 1 {
                return reject("Type cannot have projections: it doesn't have exactly one constructor");
            }
            if ind.types[j].nidx != 0 {
                return reject("Types cannot have projections: it has indices");
            }
            if impred {
                return reject("Impredicative types cannot have projections");
            }
            if eta && is_rec {
                return reject("Recursive types cannot be eta-expandable");
            }
            if j == 0 {
                eta0 = eta;
            }
        }
        // K: only the first type of a block of one, in Prop for every
        // universe, one constructor without fields
        let k = ks[0];
        if ks[1..].iter().any(|&x| x) {
            return reject("Type is incorrectly marked as K-like");
        }
        if k {
            let cs = &ind.types[0].ctors;
            if nt != 1 || !self.lv.zeroish(ind.result) || cs.len() != 1 {
                return reject("Type is incorrectly marked as K-like");
            }
            if !matches!(self.ci(cs[0]).kind, CKind::Ctor { nfields: 0, .. }) {
                return reject("Type is incorrectly marked as K-like");
            }
        }
        // large elimination: never in Prop, or a single non-impredicative
        // type without constructors, or with one and eta or K
        if large {
            if impred {
                return reject("Type is incorrectly marked as having large elimination");
            }
            if !self.lv.is_not_zero(ind.result) {
                let nc = ind.types[0].ctors.len();
                if nt > 1 || !(nc == 0 || (nc == 1 && (eta0 || k))) {
                    return reject("Type is incorrectly marked as having large elimination");
                }
            }
        }
        Ok(BlockFlags { large, k })
    }

    fn elim_only_at_zero(&mut self, ind: &Ind) -> R<bool> {
        if self.lv.is_not_zero(ind.result) {
            return Ok(false);
        }
        if ind.types.len() > 1 {
            return Ok(true);
        }
        let ctors = ind.types[0].ctors.clone();
        if ctors.len() > 1 {
            return Ok(true);
        }
        if ctors.is_empty() {
            return Ok(false);
        }
        let cr = ctors[0];
        let mut t = self.ci(cr).ty;
        let mut e = EMPTY;
        let mut i = 0u32;
        let mut to_check = Vec::new();
        while is_pi(self.tk(t)) {
            let dom = self.ta(t);
            let dv = self.thunk(dom, e, 0)?;
            if i >= ind.np {
                let s = self.infer(dom, e, 0, false)?;
                let l = self.sort_of(s, "field")?;
                if !self.lv.zeroish(l) {
                    to_check.push(i);
                }
            }
            let x = self.fresh(dv)?;
            e = self.push_env(x, e);
            t = self.tb(t);
            i += 1;
        }
        let depth = i;
        let mut args = Vec::new();
        let mut f = t;
        while self.tk(f) == APP {
            args.push(self.tb(f));
            f = self.ta(f);
        }
        for j in to_check {
            let found = args.iter().any(|&a| self.tk(a) == BVAR && self.ta(a) == depth - 1 - j);
            if !found {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn ind_app(&mut self, ind: &Ind, j: usize, idx: &[V]) -> R<V> {
        let c = self.mk_const(ind.types[j].row, ind.types[j].llr)?;
        let c = self.mk_app(c, &ind.types[j].pargs.clone())?;
        self.mk_app(c, idx)
    }

    /// Canonical name of the recursor of block type `j`: `I_j.rec` for the
    /// block's own, `I_0.rec_k` for the k-th auxiliary type.
    fn rec_name(&self, ind: &Ind, j: usize, nreal: usize) -> u32 {
        let (pre, s) = if j < nreal { (ind.canon[j], "rec".to_string()) } else { (ind.canon[0], format!("rec_{}", j - nreal + 1)) };
        self.env.st.canon.find(self.env.bytes, pre, susz::canon::Part::Str(s.as_bytes())).unwrap_or(NONE)
    }

    /// Milestone 24s: each recursor is compared with the one Lean's kernel
    /// generates (inductive.cpp mk_rec_infos, declare_recursors,
    /// mk_rec_rules), structurally: Lean's replay rejects a recursor that
    /// is not `==` to the generated one (Replay.checkPostponedRecursors), so
    /// a type or rule that is only definitionally equal is rejected too.
    /// The file's type is walked as a term (a Pi binder each, no whnf), and
    /// every binder domain and the result compared with the canonical part,
    /// built from the values the block's checks made (parameters and indices
    /// of the types after whnf, constructor fields as stated, binder
    /// domains with `consume_type_annotations`). Each rule must be the
    /// canonical right-hand side: lambdas over the parameters, motives and
    /// minor premises (domains those of the recursor type), and over the
    /// fields, then the minor premise applied to the fields and to one
    /// recursor application per recursive field.
    fn check_recursors(&mut self, ind: &Ind, nreal: usize, param_tys: &[V], recs: &[u32]) -> R<()> {
        let env = self.env;
        let nt = ind.types.len();
        if recs.len() != nt {
            return reject("expected one recursor per inductive type (auxiliary ones included)");
        }
        let elim_zero = match ind.fl {
            Some(b) => !b.large,
            None => self.elim_only_at_zero(ind)?,
        };
        let all_ctors: Vec<(usize, u32)> =
            (0..nt).flat_map(|j| ind.types[j].ctors.iter().map(move |&c| (j, c)).collect::<Vec<_>>()).collect();
        let mut k_target = match ind.fl {
            Some(b) => b.k,
            None => nt == 1 && self.lv.zeroish(ind.result),
        };
        if k_target && ind.fl.is_none() {
            let cs = &ind.types[0].ctors;
            k_target = cs.len() == 1 && matches!(self.ci(cs[0]).kind, CKind::Ctor { nfields: 0, .. });
        }
        let nminors = all_ctors.len() as u32;
        // recursors by name, one per block type
        let mut rec_rows = Vec::new();
        for j in 0..nt {
            let want = self.rec_name(ind, j, nreal);
            match recs.iter().find(|&&r| self.canon_of_row(r) == want) {
                Some(&r) if want != NONE => rec_rows.push(r),
                _ => return reject("recursor names are not <type>.rec / <type>.rec_k"),
            }
        }
        let r0 = &self.ci(rec_rows[0]);
        let lp: Vec<u32> = r0.lparams.iter().map(|&x| env.canon(x)).collect();
        let ilp: Vec<u32> = self.ci(ind.types[0].row).lparams.iter().map(|&x| env.canon(x)).collect();
        let elim_level = if elim_zero {
            if lp != ilp {
                return reject("recursor universe parameters must be the inductive's");
            }
            super::level::ZERO
        } else {
            if lp.len() != ilp.len() + 1 || lp[1..] != ilp[..] || ilp.contains(&lp[0]) {
                return reject("recursor universe parameters must be a fresh motive universe and the inductive's");
            }
            // milestone 24s: Lean names it `u`, or `u_1`, `u_2`, ... the
            // first that is not a parameter of the inductive type
            let mut i = 0u32;
            let want = loop {
                let s = if i == 0 { "u".to_string() } else { format!("u_{i}") };
                let c = self.find_name(&[s.as_str()]);
                if c == NONE || !ilp.contains(&c) {
                    break c;
                }
                i += 1;
            };
            if lp[0] != want {
                return reject("recursor motive universe is not named as Lean's kernel names it");
            }
            self.lv.param(lp[0])
        };
        let rec_lvls: Vec<u32> = lp.iter().map(|&p| self.lv.param(p)).collect();
        let rec_llr = self.ll_intern(&rec_lvls);
        for j in 0..nt {
            let rr = rec_rows[j];
            let c = &self.ci(rr);
            let CKind::Rec { all, nparams, nindices, nmotives, nminors: nm, rules, k, unsafe_: u2 } = &c.kind else {
                unreachable!()
            };
            let clp: Vec<u32> = c.lparams.iter().map(|&x| env.canon(x)).collect();
            if clp != lp {
                return reject("recursors of a mutual block disagree on universe parameters");
            }
            if *nparams != ind.np
                || *nindices != ind.types[j].nidx
                || *nmotives != nt as u32
                || *nm != nminors
                || *k != k_target
                || *u2 != ind.unsafe_
            {
                return reject("recursor facts (params, indices, motives, minors, K, safety) are wrong");
            }
            if all.len() != nreal || all.iter().zip(ind.canon.iter()).any(|(&a, &b)| env.canon(a) != b) {
                return reject("recursor: wrong `all` list");
            }
            if self.trng(c.ty) != 0 {
                return reject("recursor type has loose bound variables");
            }
            self.set_lparams(lp.clone());
            // structurally equal to the generated type, the file's type is
            // well formed as that one is; release-da checks it anyway
            if cfg!(debug_assertions) {
                self.check_type(c.ty)?;
            }
            // ---- the type, as a telescope of Pi terms
            let mut a = c.ty;
            let mut ea = EMPTY;
            // (domain, environment) of the parameter, motive and minor binders
            let mut doms: Vec<(u32, u32)> = Vec::new();
            for i in 0..ind.np as usize {
                a = self.rec_pi(a, "parameter")?;
                let want = self.sx_consume(ind, Sx::V(param_tys[i]))?;
                if !self.sx_eq(Sx::T(self.ta(a), ea, 0), want)? {
                    return reject("recursor type: parameter mismatch");
                }
                doms.push((self.ta(a), ea));
                ea = self.push_env(ind.params[i], ea);
                a = self.tb(a);
            }
            let mut motives = Vec::new();
            for m in 0..nt {
                a = self.rec_pi(a, "motive")?;
                let md = self.ta(a);
                let (idx, rest, re) = self.s_indices(ind, m, md, ea)?;
                let q = self.rec_pi(rest, "motive major")?;
                let iapp = self.ind_app(ind, m, &idx)?;
                if !self.sx_eq(Sx::T(self.ta(q), re, 0), Sx::V(iapp))? {
                    return reject("recursor type: motive major type mismatch");
                }
                let x = self.fresh(iapp)?;
                let re = self.push_env(x, re);
                let s = self.mk(Val::Sort(elim_level))?;
                if !self.sx_eq(Sx::T(self.tb(q), re, 0), Sx::V(s))? {
                    return reject("recursor type: motive must return the elimination universe");
                }
                doms.push((md, ea));
                let mty = self.thunk(md, ea, 0)?;
                let cv = self.fresh(mty)?;
                motives.push(cv);
                ea = self.push_env(cv, ea);
                a = self.tb(a);
            }
            let mut minors = Vec::new();
            for &(cj, cr) in &all_ctors {
                a = self.rec_pi(a, "minor premise")?;
                let md = self.ta(a);
                self.s_minor(ind, cj, cr, md, ea, &motives)?;
                doms.push((md, ea));
                let mty = self.thunk(md, ea, 0)?;
                let mv = self.fresh(mty)?;
                minors.push(mv);
                ea = self.push_env(mv, ea);
                a = self.tb(a);
            }
            let (idx, rest, re) = self.s_indices(ind, j, a, ea)?;
            let p = self.rec_pi(rest, "major premise")?;
            let iapp = self.ind_app(ind, j, &idx)?;
            if !self.sx_eq(Sx::T(self.ta(p), re, 0), Sx::V(iapp))? {
                return reject("recursor type: major premise type mismatch");
            }
            let major = self.fresh(iapp)?;
            let re = self.push_env(major, re);
            let mut exp = self.mk_app(motives[j], &idx)?;
            exp = self.apply(exp, major)?;
            if !self.sx_eq(Sx::T(self.tb(p), re, 0), Sx::V(exp))? {
                return reject("recursor type: result mismatch");
            }

            // ---- the rules, for the constructors of type j (none for a
            // flagged block without large elimination; rules that never
            // fire are held out of the row, env.rs)
            let rules = self.env.rec_rules_held(&self.tr, rr).unwrap_or(rules);
            let cs = ind.types[j].ctors.clone();
            let want = if ind.fl.is_some_and(|b| !b.large) { 0 } else { cs.len() };
            if rules.len() != want {
                return reject(if want == 0 {
                    "recursor of a type without large elimination has reduction rules"
                } else {
                    "recursor: wrong number of rules"
                });
            }
            self.self_vis = 3;
            let ctx = RuleCtx { doms: &doms, motives: &motives, minors: &minors, rec_rows: &rec_rows, rec_llr };
            for (ri, &(rctor, rnf, rhs)) in rules.iter().enumerate() {
                let cr = cs[ri];
                if !self.same_name(rctor, self.env.consts.name(cr)) {
                    return reject("recursor rule for the wrong constructor");
                }
                let CKind::Ctor { nfields, .. } = self.ci(cr).kind else { unreachable!() };
                if rnf != nfields {
                    return reject("recursor rule: wrong number of fields");
                }
                if (rhs as usize) >= env.main.len() || self.trng(rhs) != 0 {
                    return reject("recursor rule has loose bound variables");
                }
                if let Some(n) = self.undeclared_const(rhs) {
                    return reject(format!("recursor rule names {} which is not declared", env.name_str(n)));
                }
                let mi = all_ctors.iter().position(|&x| x == (j, cr)).unwrap();
                self.s_rule(ind, j, cr, rhs, mi, &ctx)?;
            }
            self.self_vis = 2;
        }
        Ok(())
    }

    /// The Pi term `a` (the file's recursor type is never reduced).
    fn rec_pi(&self, a: u32, what: &str) -> R<u32> {
        if !is_pi(self.tk(a)) {
            return reject(format!("recursor type: {what} binder expected"));
        }
        Ok(a)
    }

    /// The index binders of block type `j` at the start of the file's term
    /// `t` (in `e`): each domain the canonical one (the type's index binders
    /// after whnf, as Lean's mk_rec_infos walks it). Returns the index
    /// variables and the rest of the term with its environment.
    fn s_indices(&mut self, ind: &Ind, j: usize, mut t: u32, mut e: u32) -> R<(Vec<V>, u32, u32)> {
        let row = ind.types[j].row;
        let mut v = self.open_params_val(ind, j, row)?;
        let mut xs = Vec::new();
        for _ in 0..ind.types[j].nidx {
            let tw = self.whnf(v)?;
            if !self.is_pi_val(tw) {
                return reject("inductive: index binders");
            }
            let de = self.bind_dom(tw)?;
            t = self.rec_pi(t, "index")?;
            let want = self.sx_consume(ind, Sx::V(de))?;
            if !self.sx_eq(Sx::T(self.ta(t), e, 0), want)? {
                return reject("recursor type: index type mismatch");
            }
            let x = self.fresh(de)?;
            xs.push(x);
            v = self.bind_body(tw, x)?;
            e = self.push_env(x, e);
            t = self.tb(t);
        }
        Ok((xs, t, e))
    }

    /// The fields of constructor `cr` of block type `j` against the binders
    /// of the file's term `t` (in `e`, Pi binders, or lambdas for a rule):
    /// each domain the field's, with type annotations consumed. Returns the
    /// fields, the recursive ones, the constructor's result (term, env,
    /// level substitution), and the rest of `t` with its environment.
    #[allow(clippy::type_complexity)]
    fn s_fields(
        &mut self,
        ind: &Ind,
        j: usize,
        cr: u32,
        mut t: u32,
        mut e: u32,
        lam: bool,
    ) -> R<(Vec<V>, Vec<V>, (u32, u32, u32), u32, u32)> {
        let (mut ct, mut ce, ls) = self.open_params(ind, j, cr)?;
        let mut fields = Vec::new();
        let mut recf = Vec::new();
        while is_pi(self.tk(ct)) {
            let k = self.tk(t);
            if (lam && !is_lam(k)) || (!lam && !is_pi(k)) {
                return reject(if lam { "recursor rule: field binder expected" } else { "recursor type: minor field binder expected" });
            }
            let want = self.sx_consume(ind, Sx::T(self.ta(ct), ce, ls))?;
            if !self.sx_eq(Sx::T(self.ta(t), e, 0), want)? {
                return reject(if lam { "recursor rule: field type mismatch" } else { "recursor type: minor premise field mismatch" });
            }
            // the variable's type is the consumed domain; Lean's
            // is_rec_argument looks at the domain as stated
            let dv = self.sx_value(want)?;
            let x = self.fresh(dv)?;
            if self.is_rec_field(ind, self.ta(ct), ce, ls)? {
                recf.push(x);
            }
            fields.push(x);
            ce = self.push_env(x, ce);
            e = self.push_env(x, e);
            ct = self.tb(ct);
            t = self.tb(t);
        }
        Ok((fields, recf, (ct, ce, ls), t, e))
    }

    /// The minor premise of constructor `cr` of block type `j`: fields,
    /// induction hypotheses, then the motive applied to the constructor.
    fn s_minor(&mut self, ind: &Ind, j: usize, cr: u32, t: u32, e: u32, motives: &[V]) -> R<()> {
        let (fields, recf, (ct, ce, ls), mut t, mut e) = self.s_fields(ind, j, cr, t, e, false)?;
        let mut args = Vec::new();
        let mut f = ct;
        while self.tk(f) == APP {
            args.push(self.tb(f));
            f = self.ta(f);
        }
        args.reverse();
        let npj = ind.types[j].pargs.len();
        if args.len() < npj {
            return reject("constructor result");
        }
        let mut cidx = Vec::new();
        for &a in &args[npj..] {
            cidx.push(self.thunk(a, ce, ls)?);
        }
        // induction hypotheses: Π ys, motive_it uidx (u ys)
        for &u in &recf {
            t = self.rec_pi(t, "induction hypothesis")?;
            let (ys, it, uidx, ht, he) = self.s_ih_binders(ind, u, Sx::T(self.ta(t), e, 0), false)?;
            let mut exp = self.mk_app(motives[it], &uidx)?;
            let uapp = self.mk_app(u, &ys)?;
            exp = self.apply(exp, uapp)?;
            if !self.sx_eq(Sx::T(ht, he, 0), Sx::V(exp))? {
                return reject("recursor type: induction hypothesis mismatch");
            }
            let ihd = self.thunk(self.ta(t), e, 0)?;
            let ih = self.fresh(ihd)?;
            e = self.push_env(ih, e);
            t = self.tb(t);
        }
        let c = self.mk_const(cr, ind.types[j].llr)?;
        let c = self.mk_app(c, &ind.types[j].pargs.clone())?;
        let capp = self.mk_app(c, &fields)?;
        let mut exp = self.mk_app(motives[j], &cidx)?;
        exp = self.apply(exp, capp)?;
        if !self.sx_eq(Sx::T(t, e, 0), Sx::V(exp))? {
            return reject("recursor type: minor premise result mismatch");
        }
        Ok(())
    }

    /// The binders `ys` of an induction hypothesis for recursive field `u`
    /// (Pi binders in a minor premise, lambdas in a rule) at the start of
    /// `x`: the binders of u's type after whnf, domains consumed. Returns
    /// the variables, the block type `u` belongs to, its indices, and the
    /// rest of `x` as (term, env).
    #[allow(clippy::type_complexity)]
    fn s_ih_binders(&mut self, ind: &Ind, u: V, x: Sx, lam: bool) -> R<(Vec<V>, usize, Vec<V>, u32, u32)> {
        let uty = self.fv_type(u);
        let mut ut = self.whnf(uty)?;
        let mut ys = Vec::new();
        let Sx::T(mut t, mut e, 0) = self.sx_norm(x)? else {
            return reject("recursor: induction hypothesis shape");
        };
        while self.is_pi_val(ut) {
            let k = self.tk(t);
            if (lam && !is_lam(k)) || (!lam && !is_pi(k)) {
                return reject("recursor: induction hypothesis binder expected");
            }
            let ud = self.bind_dom(ut)?;
            let want = self.sx_consume(ind, Sx::V(ud))?;
            if !self.sx_eq(Sx::T(self.ta(t), e, 0), want)? {
                return reject("recursor: induction hypothesis argument mismatch");
            }
            let y = self.fresh(ud)?;
            ys.push(y);
            e = self.push_env(y, e);
            t = self.tb(t);
            let ub = self.bind_body(ut, y)?;
            ut = self.whnf(ub)?;
        }
        let Some(it) = self.valid_ind_app_val(ind, ut, true)? else { return reject("recursive field") };
        let (_, _, usp) = self.const_head(ut).unwrap();
        let uargs = self.app_args(usp).unwrap();
        let uidx: Vec<V> = uargs[ind.types[it].pargs.len()..].to_vec();
        Ok((ys, it, uidx, t, e))
    }

    /// Rule `rhs` for constructor `cr` (minor premise `mi`) of block type `j`.
    fn s_rule(&mut self, ind: &Ind, j: usize, cr: u32, rhs: u32, mi: usize, cx: &RuleCtx<'_>) -> R<()> {
        let np = ind.np as usize;
        let nmot = cx.motives.len();
        let mut r = rhs;
        let mut er = EMPTY;
        for (k, &(dt, de)) in cx.doms.iter().enumerate() {
            if !is_lam(self.tk(r)) {
                return reject("recursor rule: binder expected");
            }
            if !self.sx_eq(Sx::T(self.ta(r), er, 0), Sx::T(dt, de, 0))? {
                return reject("recursor rule: binder type differs from the recursor's");
            }
            let var = if k < np {
                ind.params[k]
            } else if k < np + nmot {
                cx.motives[k - np]
            } else {
                cx.minors[k - np - nmot]
            };
            er = self.push_env(var, er);
            r = self.tb(r);
        }
        let (fields, recf, _, r, er) = self.s_fields(ind, j, cr, r, er, true)?;
        let Some((h, args)) = self.sx_view(Sx::T(r, er, 0))? else {
            return reject("recursor rule does not apply the minor premise");
        };
        if !self.sx_eq(h, Sx::V(cx.minors[mi]))? {
            return reject("recursor rule applies the wrong minor premise");
        }
        if args.len() != fields.len() + recf.len() {
            return reject("recursor rule: wrong number of arguments to the minor premise");
        }
        for (i, &f) in fields.iter().enumerate() {
            if !self.sx_eq(args[i], Sx::V(f))? {
                return reject("recursor rule: field argument mismatch");
            }
        }
        for (k, &u) in recf.iter().enumerate() {
            let (ys, it, uidx, ht, he) = self.s_ih_binders(ind, u, args[fields.len() + k], true)?;
            let rc = self.mk_const(cx.rec_rows[it], cx.rec_llr)?;
            let mut exp = self.mk_app(rc, &ind.params.clone())?;
            exp = self.mk_app(exp, cx.motives)?;
            exp = self.mk_app(exp, cx.minors)?;
            exp = self.mk_app(exp, &uidx)?;
            let uapp = self.mk_app(u, &ys)?;
            exp = self.apply(exp, uapp)?;
            if !self.sx_eq(Sx::T(ht, he, 0), Sx::V(exp))? {
                return reject("recursor rule: induction hypothesis argument mismatch");
            }
        }
        Ok(())
    }

    pub fn fv_type(&self, v: V) -> V {
        match self.val(v) {
            Val::Neu { head: Head::FVar(i), .. } => self.fv_ty[i as usize],
            _ => v,
        }
    }

    /// A constant in term `t` that is unknown or not visible here.
    fn undeclared_const(&mut self, t: u32) -> Option<u32> {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match self.tk(t) {
                CONST => {
                    let r = self.env.row(self.ta(t));
                    if r == NONE || !self.visible(r) {
                        return Some(self.ta(t));
                    }
                }
                APP => {
                    stack.push(self.ta(t));
                    stack.push(self.tb(t));
                }
                LET => {
                    stack.push(self.ta(t));
                    stack.push(self.tb(t));
                    stack.push(self.let_body(t));
                }
                PROJ => stack.push(self.ta(t)),
                k if is_lam(k) || is_pi(k) => {
                    stack.push(self.ta(t));
                    stack.push(self.tb(t));
                }
                _ => {}
            }
        }
        None
    }

    // ---- milestone 24s: structural comparison of syntactic closures

    /// A variable read through its environment, a thunk as its term.
    fn sx_norm(&mut self, mut x: Sx) -> R<Sx> {
        loop {
            match x {
                Sx::T(t, e, _) if self.tk(t) == BVAR => x = Sx::V(self.env_get(e, self.ta(t))?),
                Sx::V(v) => match self.val(v) {
                    Val::Thunk { term, env, ls } => x = Sx::T(term, env, ls),
                    _ => return Ok(x),
                },
                _ => return Ok(x),
            }
        }
    }

    fn sx_value(&mut self, x: Sx) -> R<V> {
        match x {
            Sx::T(t, e, ls) => self.thunk(t, e, ls),
            Sx::V(v) => Ok(v),
        }
    }

    /// `x` (normalized) is an application.
    fn sx_is_app(&self, x: Sx) -> bool {
        match x {
            Sx::T(t, _, _) => self.tk(t) == APP,
            Sx::V(v) => matches!(self.val(v), Val::Neu { spine, .. } if spine != EMPTY),
        }
    }

    /// Head and arguments of `x`, its applications flattened through
    /// variables bound to applications. None: a spine with a projection.
    fn sx_view(&mut self, x: Sx) -> R<Option<(Sx, Vec<Sx>)>> {
        let mut args = Vec::new();
        let mut cur = self.sx_norm(x)?;
        loop {
            match cur {
                Sx::T(t, e, ls) if self.tk(t) == APP => {
                    args.push(Sx::T(self.tb(t), e, ls));
                    cur = self.sx_norm(Sx::T(self.ta(t), e, ls))?;
                }
                Sx::V(v) => {
                    if let Val::Neu { head, spine } = self.val(v) {
                        if spine != EMPTY {
                            let Some(sp) = self.app_args(spine) else { return Ok(None) };
                            for &a in sp.iter().rev() {
                                args.push(Sx::V(a));
                            }
                            cur = Sx::V(self.intern(Val::Neu { head, spine: EMPTY })?);
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
        args.reverse();
        Ok(Some((cur, args)))
    }

    /// What a normalized closure that is not an application is.
    fn sx_atom(&mut self, x: Sx) -> Atom {
        match x {
            Sx::T(t, e, ls) => {
                let n = self.node(t);
                match n.kind {
                    CONST => {
                        let llr = self.lsub_ll(t, ls);
                        Atom::Const(self.env.canon(n.a), smallvec::SmallVec::from_slice(self.ll_get(llr)))
                    }
                    SORT => Atom::Sort(self.lsub(n.a, ls)),
                    NAT | STR | BYTES => Atom::Lit(n.a),
                    PROJ => Atom::Proj(self.env.canon(self.proj_name(t)), n.b, Sx::T(n.a, e, ls)),
                    LET => Atom::Let(t, e, ls),
                    k if is_lam(k) || is_pi(k) => Atom::Bind(t, e, ls),
                    _ => Atom::None,
                }
            }
            Sx::V(v) => match self.val(v) {
                Val::Neu { head: Head::Const(r, l), spine: EMPTY } => {
                    Atom::Const(self.canon_of_row(r), smallvec::SmallVec::from_slice(self.ll_get(l)))
                }
                Val::Neu { head: Head::FVar(i), spine: EMPTY } => Atom::FVar(i),
                Val::Sort(l) => Atom::Sort(l),
                Val::Lit(i) => Atom::Lit(i),
                Val::Clo { term, env, ls } | Val::CloI { term, env, ls } => Atom::Bind(term, env, ls),
                _ => Atom::None,
            },
        }
    }

    fn sx_lit_eq(&self, i: u32, j: u32) -> bool {
        i == j
            || match (self.lit(i), self.lit(j)) {
                (LitVal::Nat(a), LitVal::Nat(b)) => a == b,
                (LitVal::Str(a), LitVal::Str(b)) => a == b,
                (LitVal::Bytes(a), LitVal::Bytes(b)) => a == b,
                _ => false,
            }
    }

    /// Whether two parameters name the same nested occurrence: exactly
    /// equal, binder names and infos included. The looser comparison goes
    /// first, so that the names, which cost a pass over the file, are only
    /// read for terms that differ in nothing else.
    fn sx_same(&mut self, x: Sx, y: Sx) -> R<bool> {
        Ok(self.sx_compare(SxEq::Replay, x, y)? && self.sx_compare(SxEq::Nested, x, y)?)
    }

    /// The replay comparison of exported and generated recursor syntax.
    fn sx_eq(&mut self, x: Sx, y: Sx) -> R<bool> {
        self.sx_compare(SxEq::Replay, x, y)
    }

    fn sx_compare(&mut self, mode: SxEq, x: Sx, y: Sx) -> R<bool> {
        if x == y {
            return Ok(true);
        }
        self.tick()?;
        let x = self.sx_norm(x)?;
        let y = self.sx_norm(y)?;
        if x == y {
            return Ok(true);
        }
        if !self.ind_memo.use_memo() {
            return self.sx_eq_go(mode, x, y);
        }
        if self.ind_memo.eq.contains(&(mode, x, y)) {
            #[cfg(debug_assertions)]
            assert!(self.sx_eq_go(mode, x, y)?, "structural equality memo: a pair found equal is not");
            return Ok(true);
        }
        let b = self.sx_eq_go(mode, x, y)?;
        if b {
            self.ind_memo.eq.insert((mode, x, y));
        }
        Ok(b)
    }

    fn sx_eq_go(&mut self, mode: SxEq, x: Sx, y: Sx) -> R<bool> {
        if let (Sx::T(a, _, la), Sx::T(b, _, lb)) = (x, y) {
            if a == b && la == lb && self.trng(a) == 0 {
                return Ok(true);
            }
        }
        let (xa, ya) = (self.sx_is_app(x), self.sx_is_app(y));
        if xa || ya {
            if !(xa && ya) {
                return Ok(false);
            }
            let Some((hx, ax)) = self.sx_view(x)? else { return Ok(false) };
            let Some((hy, ay)) = self.sx_view(y)? else { return Ok(false) };
            if ax.len() != ay.len() || !self.sx_compare(mode, hx, hy)? {
                return Ok(false);
            }
            for i in 0..ax.len() {
                if !self.sx_compare(mode, ax[i], ay[i])? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(match (self.sx_atom(x), self.sx_atom(y)) {
            (Atom::Const(a, la), Atom::Const(b, lb)) => a == b && la == lb,
            (Atom::FVar(a), Atom::FVar(b)) => a == b,
            (Atom::Sort(a), Atom::Sort(b)) => a == b,
            (Atom::Lit(a), Atom::Lit(b)) => self.sx_lit_eq(a, b),
            (Atom::Proj(sa, ia, xa), Atom::Proj(sb, ib, xb)) => sa == sb && ia == ib && self.sx_compare(mode, xa, xb)?,
            (Atom::Bind(ta, ea, la), Atom::Bind(tb, eb, lb)) => {
                let same = match mode {
                    SxEq::Nested => {
                        ta == tb
                            || self.tk(ta) == self.tk(tb)
                                && self.same_name(self.env.binder_name(ta), self.env.binder_name(tb))
                    }
                    SxEq::Replay => is_pi(self.tk(ta)) == is_pi(self.tk(tb)),
                };
                if !same {
                    return Ok(false);
                }
                if !self.sx_compare(mode, Sx::T(self.ta(ta), ea, la), Sx::T(self.ta(tb), eb, lb))? {
                    return Ok(false);
                }
                let v = self.sx_var()?;
                let (ea2, eb2) = (self.push_env(v, ea), self.push_env(v, eb));
                self.sx_compare(mode, Sx::T(self.tb(ta), ea2, la), Sx::T(self.tb(tb), eb2, lb))?
            }
            (Atom::Let(ta, ea, la), Atom::Let(tb, eb, lb)) => {
                // Either can come from a proof: a field's type is reduced
                // to find an induction hypothesis, and that opens theorems.
                let (na, ba, da) = self.let_parts(ta);
                let (nb, bb, db) = self.let_parts(tb);
                if da != db || (mode == SxEq::Nested && !self.same_name(na, nb)) {
                    return Ok(false);
                }
                if !self.sx_compare(mode, Sx::T(self.ta(ta), ea, la), Sx::T(self.ta(tb), eb, lb))?
                    || !self.sx_compare(mode, Sx::T(self.tb(ta), ea, la), Sx::T(self.tb(tb), eb, lb))?
                {
                    return Ok(false);
                }
                let v = self.sx_var()?;
                let (ea2, eb2) = (self.push_env(v, ea), self.push_env(v, eb));
                self.sx_compare(mode, Sx::T(ba, ea2, la), Sx::T(bb, eb2, lb))?
            }
            _ => false,
        })
    }

    /// A variable for a binder entered on both sides of a comparison.
    fn sx_var(&mut self) -> R<V> {
        let d = self.mk(Val::Sort(super::level::ZERO))?;
        self.fresh(d)
    }

    /// Lean consumes these annotations when generating recursors. An
    /// export supplies their definitions, so check that dropping a wrapper
    /// preserves this binder's domain before comparing recursor syntax.
    fn sx_consume(&mut self, ind: &Ind, mut x: Sx) -> R<Sx> {
        loop {
            let n = self.sx_norm(x)?;
            if !self.sx_is_app(n) {
                return Ok(n);
            }
            let Some((h, args)) = self.sx_view(n)? else { return Ok(n) };
            let Atom::Const(c, levels) = self.sx_atom(h) else { return Ok(n) };
            let arity = if c == ind.ann[0] || c == ind.ann[1] {
                1
            } else if c == ind.ann[2] || c == ind.ann[3] {
                2
            } else {
                return Ok(n);
            };
            if args.len() != arity {
                return Ok(n);
            }
            let row = self.env.known_row(c);
            if row == NONE || !self.visible(row) {
                return reject("unknown parameter annotation");
            }
            self.tr.builtin(row);
            let info = self.ci(row);
            if !matches!(info.kind, CKind::Defn { safety: 0, .. }) || levels.len() != info.lparams.len() {
                return reject("invalid parameter annotation");
            }
            // Check each use, including both layers of a nested annotation.
            // Definitional equality also handles an identity written via an alias.
            let domain = self.sx_value(n)?;
            let arg = self.sx_value(args[0])?;
            let ty = self.infer_val(arg)?;
            self.sort_of(ty, "parameter annotation")?;
            if !self.defeq(domain, arg)? {
                return reject("parameter annotation changes the binder type");
            }
            x = args[0];
        }
    }
}

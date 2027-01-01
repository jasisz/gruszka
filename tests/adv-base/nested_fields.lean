-- Vectors for nested occurrences in a constructor's field, and what reduction
-- leaves of them.
-- The fields are given to the kernel as they are: the elaborator would reduce
-- the redexes. With Lean 4.38 on PATH (writes into the directory it runs in):
--   lean --run nested_fields.lean
--   for v in $(cat names); do LEAN_PATH=.:$(lean --print-libdir) \
--     leanexport --export-unsafe vectors -- $v | \
--     sed 's/"isUnsafe":true/"isUnsafe":false/g' > $v.ndjson; done
-- The verdict in the name is that of Lean's kernel, asked here. A bad_ type
-- is declared unsafe, which skips the positivity check, to have the
-- recursors made; the export takes the flag back. What Lean does not take even
-- then is filled in afterwards (`Typed`).
import Lean
open Lean Meta

def ty : Expr := .sort (.succ .zero)
def nat : Expr := .const ``Nat []
def arr (a b : Expr) : Expr := .forallE `a a b .default
def list (a : Expr) : Expr := .app (.const ``List [.zero]) a
def F : Expr := .bvar 1
def A : Expr := .bvar 0
/-- the variables of `e`, `n` binders further in -/
def up (e : Expr) (n : Nat := 1) : Expr := e.liftLooseBVars 0 n
def FA : Expr := .app F A
/-- `Nat.rec Nat (fun _ _ => s) n : Type` -/
def natRec (s n : Expr) : Expr :=
  mkApp4 (.const ``Nat.rec [.succ (.succ .zero)]) (.lam `n nat ty .default) nat (.lam `n nat (.lam `x ty (up s 2) .default) .default) n
/-- `let x := v; b` -/
def drop (v b : Expr) : Expr := .letE `x ty v (up b) false
/-- `∀ e : (∀ a b : Type, a = b), sub a b (e a b)`, where `sub a b h` is
`Eq.rec Nat h`: rule K reduces it to `Nat` if `a` and `b` are one type -/
def ruleK (a b : Expr) : Expr :=
  let all := .forallE `a ty (.forallE `b ty (mkApp3 (.const ``Eq [.succ (.succ .zero)]) ty (.bvar 1) (.bvar 0)) .default) .default
  .forallE `e all (mkApp3 (.const `sub []) (up a) (up b) (mkApp2 (.bvar 0) (up a) (up b))) .default
def subType : Expr :=
  .forallE `a ty (.forallE `b ty (arr (mkApp3 (.const ``Eq [.succ (.succ .zero)]) ty (.bvar 1) (.bvar 0)) ty) .default) .default
def subValue : Expr :=
  let two : Level := .succ (.succ .zero)
  let eq (a b : Expr) := mkApp3 (.const ``Eq [two]) ty a b
  .lam `a ty (.lam `b ty (.lam `h (eq (.bvar 1) (.bvar 0))
    (mkAppN (.const ``Eq.rec [two, two]) #[ty, .bvar 2, .lam `b ty (.lam `h (eq (.bvar 3) (.bvar 0)) ty .default) .default, nat, .bvar 1, .bvar 0])
    .default) .default) .default

def ind (n : Name) (np : Nat) (t : Expr) (cs : List (Name × Expr)) (unsf := false) : Declaration :=
  .inductDecl [] np [{
    name := n, type := t, ctors := cs.map fun (c, e) => { name := n ++ c, type := e }
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := true }] unsf
/-- `C (F : Type → Type) (α : Type) | mk : field → C F α` -/
def box (n : Name) (field : Expr) : Declaration :=
  let bind (b : Expr) := Expr.forallE `F (arr ty ty) (.forallE `α ty b .default) .default
  ind n 2 (bind ty) [(`mk, bind (arr field (up (mkApp2 (.const n []) F A))))]
/-- `T | leaf | node : field → T` -/
def tree (n : Name) (field : Expr) (unsf : Bool) : Declaration :=
  let T := Expr.const n []
  ind n 0 ty [(`leaf, T), (`node, arr field T)] unsf

/-- the vector's name, the field -/
def fields : List (String × (Expr → Expr)) :=
  -- Lean reduces the head of the field, not an argument: what a step there
  -- would drop is still an occurrence
  [("dropped_let", fun T => .app (.const `ax []) (drop (list T) nat)),
   ("dropped_beta", fun T => .app (.const `ax []) (.app (.lam `x ty nat .default) (list T))),
   ("dropped_major", fun T => .forallE `n nat (natRec nat (drop (list T) (.bvar 0))) .default),
   -- `List T` is replaced and `let x := T; List x` is not: two types to rule K
   ("rule_k", fun T => ruleK (list T) (.letE `x ty T (list (.bvar 0)) false)),
   -- nor is the index `List T` of the first `Tag T (List T)`
   ("rule_k_index", fun T => ruleK (mkApp2 (.const `Tag []) T (list T)) (.letE `x ty (list T) (mkApp2 (.const `Tag []) T (.bvar 0)) false)),
   -- these are dropped by the reduction of the head
   ("dropped_head", fun T => drop (list T) nat),
   ("dropped_literal_major", fun T => natRec nat (drop (list T) (.lit (.natVal 3))))]

/-! Occurrences that a container's parameter is the head of: with
`C F α | mk : F α → C F α`, the block `T | leaf | node : C List T → T` has
the nested occurrence `List T` in C's field. -/

/-- the vector's name, F's argument, the field of the container -/
def boxes : List (String × Expr × Expr) :=
  let L := Expr.const ``List [.zero]
  [("app", L, FA),
   ("twice", L, .app F FA),
   ("partial", .app (.const ``Prod [.zero, .zero]) nat, FA),
   ("in_minor", L, natRec FA (.lit (.natVal 3))),
   -- what a beta or zeta step puts together is no occurrence
   ("beta", L, .app (.lam `G (arr ty ty) (.app A F) .default) F),
   ("beta_arg", L, .app (.lam `x ty (.app (up F) A) .default) A),
   ("let", L, .letE `G (arr ty ty) F (.app A F) false),
   ("lambda", .lam `x ty (list A) .default, FA),
   ("negative", L, arr FA nat),
   -- as in `fields`
   ("dropped_let", L, .app (.const `ax []) (drop FA nat)),
   ("dropped_beta", L, .app (.const `ax []) (.app (.lam `x ty nat .default) FA)),
   ("dropped_major", L, .forallE `n nat (natRec nat (drop (up FA) A)) .default),
   ("rule_k", L, ruleK FA (.letE `x ty A (.app (up F) (.bvar 0)) false))]

/-! Lean types the constructors after the replacement: `List T` is a type of its
own then, and `@List.nil T` is not in it. -/

/-- `C (α₁ .. αₙ : Type) | mk : box → C α₁ .. αₙ` (`αₙ` is `.bvar i` in field
`i`) and `T | leaf | node : fields → T`; with `index`, `mk` or, without a box,
`node` returns the family at that number. For an ill-typed `T` Lean makes the
recursors with `gap A : A`, `size A : Nat` or `hole A x : Nat` in the place
where `fill` then puts the term that does not fit. -/
structure Typed where
  name : String
  params : Nat := 1
  box : List Expr := []
  node : Expr → List Expr
  index : Option Expr := none
  fill : Expr → Option Expr := fun _ => none

def gap (a : Expr) : Expr := .app (.const `gap []) a
def hole (a x : Expr) : Expr := mkApp2 (.const `hole []) a x
/-- `on A x`, which is `Nat` -/
def on (a x : Expr) : Expr := mkApp2 (.const `on []) a x
def prod (a b : Expr) : Expr := mkApp2 (.const ``Prod [.zero, .zero]) a b
def zero : Expr := .lit (.natVal 0)
/-- `atNat (fun _ => List.length [a])`, which is 1: `atNat f` is `f Nat` -/
def viaNat (a : Expr) : Expr :=
  let l (n : Name) := Expr.app (.const n [.succ .zero]) ty
  .app (.const `atNat [])
    (.lam `x ty (.app (l ``List.length) (mkApp2 (l ``List.cons) (up a) (l ``List.nil))) .default)
def nil : Expr → Option Expr
  | .app (.const `gap _) (.app (.const ``List _) a) => some (.app (.const ``List.nil [.zero]) a)
  | _ => none
/-- the index `size Nat` as the projection of the field before it, which the
recursor's minor premise has in `node p` -/
def sndIndex : Expr → Option Expr
  | .app (.app motive (.app (.const `size _) _)) (.app node p) => some (mkApp2 motive (.proj ``Prod 1 p) (.app node p))
  | .app T (.app (.const `size _) _) => some (.app T (.proj ``Prod 1 (.bvar 0)))
  | _ => none

def typed : List Typed :=
  [{ name := "nil", node := fun T => [on (list T) (gap (list T))], fill := nil },
   { name := "nil_in_box", box := [on (list A) (gap (list A))], node := fun T => [.app (.const `C []) T], fill := nil },
   -- in the argument of another occurrence, which its auxiliary type reads
   { name := "nil_in_argument", node := fun T => [list (on (list T) (gap (list T)))], fill := nil },
   -- of type `List T` only once `L` is unfolded
   { name := "delta", node := fun T => [on (list T) (gap (list T))]
     fill := fun | .app (.const `gap _) (.app (.const ``List _) a) => some (gap (.app (.const `L []) a)) | _ => none },
   -- a field has the replaced type in what comes after it
   { name := "field", node := fun T => [list T, on (list T) (.bvar 0)] },
   { name := "projection", node := fun T => [prod T nat, on nat (hole (prod T nat) (.bvar 0))]
     fill := fun | .app (.app (.const `hole _) _) p => some (.proj ``Prod 1 p) | _ => none },
   { name := "projection_in_result", node := fun T => [prod (.app T zero) nat], index := some (.app (.const `size []) nat), fill := sndIndex },
   { name := "projection_in_box_result", box := [prod A nat], node := fun T => [mkApp2 (.const `C []) T zero]
     index := some (.app (.const `size []) nat), fill := sndIndex },
   -- Lean does not enter the indices of an occurrence: `hole (List T) x` there
   { name := "index", box := [A, drop (mkApp3 (.const `Fam []) F (.app (.const `size []) F) zero) nat]
     node := fun T => [.app (.const `C []) (list T)]
     fill := fun | .app (.const `size _) a => some (hole a (.bvar 0)) | _ => none },
   -- a lambda with an occurrence, applied before `Nat.rec` has its constructor
   { name := "lambda", node := fun T => [natRec (list T) (viaNat (list T))] },
   { name := "lambda_negative", node := fun T => [natRec (arr (list T) nat) (viaNat (list T))] },
   -- no constructor of the enlarged block has `List T`: no auxiliary type
   { name := "unread_parameter", box := [nat], node := fun T => [.app (.const `C []) (list T)] },
   { name := "unread_negative", params := 2, box := [F], node := fun T => [mkApp2 (.const `C []) (list T) (arr (list T) nat)] },
   { name := "under_binder", box := [arr nat (up A)], node := fun T => [.app (.const `C []) (list T)] },
   { name := "shapes", node := fun T => [
       .letE `x ty (list T) (.bvar 0) false, .letE `x ty nat (list T) false,
       .proj ``Prod 0 (mkApp4 (.const ``Prod.mk [.succ .zero, .succ .zero]) ty ty (list T) nat),
       on (arr (list T) nat) (.lam `l (list T) zero .default)] },
   -- `Lv.{u} α | mk : Lw.{u} α unit.{u} → Lv α`: containers with levels of their
   -- own, and occurrences that differ in them alone
   { name := "levels", node := fun T => [.app (.const `Lv [.zero]) T, .app (.const `Lv [.succ .zero]) T] },
   -- beside the auxiliary type for `List T`, a `List T` that zeta makes
   { name := "revealed", node := fun T => [list T, .letE `x ty T (list (.bvar 0)) false] }]

def tele (doms : List Expr) (r : Expr) : Expr := doms.foldr (fun d b => .forallE `a d b .default) r
/-- the declarations of `t`: `C` (named `c`) and `T` (named `n`) -/
def Typed.decls (t : Typed) (c n : Name) (unsf : Bool) : List Declaration :=
  let T := Expr.const n []
  let atC (e : Expr) : Expr := e.replace fun | .const `C _ => some (.const c []) | _ => none
  let (inBox, inTree) := if t.box.isEmpty then (none, t.index) else (t.index, none)
  let family (i : Option Expr) := if i.isSome then arr nat ty else ty
  let at_ (e : Expr) (i : Option Expr) := (i.map (.app e ·)).getD e
  let over := tele (List.replicate t.params ty)
  let Cα := mkAppN (.const c []) ((Array.range t.params).map fun i => .bvar (t.box.length + t.params - 1 - i))
  let box := ind c t.params (over (family inBox)) [(`mk, over (tele t.box (at_ Cα inBox)))]
  let tree := ind n 0 (family inTree) [(`leaf, at_ T (inTree.map fun _ => zero)), (`node, tele ((t.node T).map atC) (at_ T inTree))] unsf
  if t.box.isEmpty then [tree] else [box, tree]
def Typed.filled (t : Typed) (c n : Name) : List Declaration :=
  let f (e : Expr) := e.replace t.fill
  (t.decls c n false).map fun
    | .inductDecl ls np ts u => .inductDecl ls np (ts.map fun d => { d with ctors := d.ctors.map fun k => { k with type := f k.type } }) u
    | d => d
/-- `c` with `fill` done in its type and rules -/
def fillIn (fill : Expr → Option Expr) (c : ConstantInfo) : ConstantInfo :=
  let f (v : ConstantVal) := { v with type := v.type.replace fill }
  match c with
  | .ctorInfo v => .ctorInfo { v with toConstantVal := f v.toConstantVal }
  | .recInfo v => .recInfo { v with toConstantVal := f v.toConstantVal, rules := v.rules.map fun r => { r with rhs := r.rhs.replace fill } }
  | c => c

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  let act : CoreM Unit := do
    let mut names := #[]
    let decide (v : String) (t : Name → Expr) : CoreM String := do
      let ok := (← getEnv).toKernelEnv.addDecl {} (tree `T (t `T) false) matches .ok _
      let n := (if ok then "good_" else "bad_") ++ v
      addDecl (tree (.mkSimple n) (t (.mkSimple n)) !ok)
      return n
    addDecl (.axiomDecl { name := `ax, levelParams := [], type := arr ty ty, isUnsafe := false })
    addDecl (.defnDecl { name := `sub, levelParams := [], type := subType, value := subValue, hints := .abbrev, safety := .safe })
    addDecl (ind `Tag 1 (arr ty (arr ty ty))
      [(`mk, .forallE `α ty (arr A (mkApp2 (.const `Tag []) F nat)) .default)])
    for (v, field) in fields do
      names := names.push (← decide ("nested_occurrence_" ++ v) fun T => field (.const T []))
    for (v, f, field) in boxes do
      let c := Name.mkSimple ("C_" ++ v)
      addDecl (box c field)
      names := names.push (← decide ("nested_param_head_" ++ v) fun T => mkApp2 (.const c []) f (.const T []))
    -- the parameter's value holds one of the two indices:
    -- `Fam (α : Type) : Nat → Nat → Type`, `C (F : Nat → Type) | mk : F 1 → C F`, `C (Fam T 0)`
    let one (i : Nat) := Expr.lit (.natVal i)
    addDecl (ind `Fam 1 (arr ty (arr nat (arr nat ty)))
      [(`mk, .forallE `α ty (arr A (mkApp3 (.const `Fam []) F (one 0) (one 1))) .default)])
    addDecl (ind `C_index 1 (arr (arr nat ty) ty)
      [(`mk, .forallE `F (arr nat ty) (arr (.app A (one 1)) (.app (.const `C_index []) F)) .default)])
    names := names.push (← decide "nested_param_head_index" fun T =>
      .app (.const `C_index []) (mkApp2 (.const `Fam []) (.const T []) (one 0)))
    let ax (n : Name) (t : Expr) := addDecl (.axiomDecl { name := n, levelParams := [], type := t, isUnsafe := false })
    let all (b : Expr) : Expr := .forallE `α ty b .default
    ax `gap (all A)
    ax `size (arr ty nat)
    ax `hole (all (arr A nat))
    let df (n : Name) (t v : Expr) := addDecl (.defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
    df `on (all (arr A ty)) (.lam `α ty (.lam `x A nat .default) .default)
    df `L (arr ty ty) (.lam `α ty (list A) .default)
    df `atNat (arr (arr ty nat) nat) (.lam `f (arr ty nat) (.app A nat) .default)
    let u := Level.param `u
    let unit := mkApp2 (.const `Lw [u]) A (.const ``PUnit.unit [.succ u])
    let lv (n : Name) (t : Expr) (c : Expr) := addDecl (.inductDecl [`u] 1 [{
      name := n, type := all t, ctors := [{ name := n ++ `mk, type := all c }]
      isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := true }] false)
    lv `Lw (arr (.const ``PUnit [.succ u]) ty) unit
    lv `Lv ty (arr unit (.app (.const `Lv [u]) (up A)))
    let mut fills : NameMap (Expr → Option Expr) := {}
    for t in typed do
      let mut env := (← getEnv).toKernelEnv
      let mut ok := true
      for d in t.filled `C `T do
        match env.addDecl {} d with
        | .ok e => env := e
        | .error _ => ok := false
      let n := Name.mkSimple ((if ok then "good_" else "bad_") ++ "nested_typing_" ++ t.name)
      let c := Name.mkSimple ("C_typing_" ++ t.name)
      for d in t.decls c n !ok do addDecl d
      fills := (fills.insert n t.fill).insert c t.fill
      names := names.push n.toString
    IO.FS.writeFile "names" ("\n".intercalate names.toList ++ "\n")
    let data ← mkModuleData (← getEnv)
    let constants := data.constants.map fun c => ((fills.find? c.name.getRoot).map (fillIn · c)).getD c
    saveModuleDataParts `vectors #[("vectors.olean", { data with constants })]
  discard <| act.toIO { fileName := "", fileMap := default } { env := env.setMainModule `vectors }

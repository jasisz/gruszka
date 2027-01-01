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
-- recursors made; the export takes the flag back.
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
    IO.FS.writeFile "names" ("\n".intercalate names.toList ++ "\n")
    writeModule (← getEnv) "vectors.olean"
  discard <| act.toIO { fileName := "", fileMap := default } { env := env.setMainModule `vectors }

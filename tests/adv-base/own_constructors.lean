-- Vectors for constructors whose types use the block's own constructors, by
-- name or in a projection. None is declared when Lean checks the types.
-- With Lean 4.38 on PATH (writes into the directory it runs in):
--   lean --run own_constructors.lean
--   for v in $(cat names); do LEAN_PATH=.:$(lean --print-libdir) \
--     leanexport vectors -- $v > $v.ndjson; done
--   # as a 3.1 export, without the flags: Lean before 4.38 checks a nested
--   # argument (`Phantom T T.base`) once the block is declared, 4.38 does not
--   sed 's/"version":"3.2.0"/"version":"3.1.0"/g; s/"hasEta":[a-z]*,"hasLargeElim":[a-z]*,"hasProjections":[a-z]*,"isImpredicative":[a-z]*,"isK":[a-z]*,/"isReflexive":false,/g' \
--     bad_own_constructor_after_argument.ndjson > t && mv t bad_own_constructor_after_argument.ndjson
-- Lean's kernel refuses them all (asked here), so they are declared with
-- `gap A : A` and `hole A x : Nat`, and the uses are put in afterwards.
import Lean
open Lean

def ty : Expr := .sort (.succ .zero)
def nat : Expr := .const ``Nat []
def tele (doms : List Expr) (r : Expr) : Expr := doms.foldr (fun d b => .forallE `a d b .default) r
def gap (a : Expr) : Expr := .app (.const `gap []) a
def hole (a x : Expr) : Expr := mkApp2 (.const `hole []) a x
/-- `on A x`, which is `Nat` -/
def on (a x : Expr) : Expr := mkApp2 (.const `on []) a x
def phantom (a x : Expr) : Expr := mkApp2 (.const `Phantom []) a x

/-- types without parameters, their constructors with their fields -/
def block (ts : List (Name × List (Name × List Expr))) (np := 0) : Declaration :=
  .inductDecl [] np (ts.map fun (n, cs) => {
    name := n, type := ty, ctors := cs.map fun (c, fs) => { name := n ++ c, type := tele fs (.const n []) }
    isImpredicative := false, isK := false, hasProjections := cs.length == 1, hasEta := false, hasLargeElim := true }) false

/-- the vector's name, its block (`T`, and `T.B` beside it), what goes into the gaps -/
def vectors : List (String × (Name → List (Name × List (Name × List Expr))) × (Name → Expr → Option Expr)) :=
  let proj (i : Nat) (s : Name) : Expr → Option Expr
    | .app (.app (.const `hole _) _) x => some (.proj s i x) | _ => none
  let base (T : Name) : Expr → Option Expr
    | .app (.const `gap _) _ => some (.const (T ++ `base) []) | _ => none
  [("own_projection", fun T => let t := Expr.const T []
      [(T, [(`mk, [nat, t, on nat (hole t (.bvar 0))])])], proj 0),
   ("own_projection_mutual", fun T => let t := Expr.const T []
      [(T, [(`mk, [nat, nat])]), (T ++ `B, [(`base, []), (`mk, [t, on nat (hole t (.bvar 0))])])], proj 1),
   ("own_constructor_in_argument", fun T => let t := Expr.const T []
      [(T, [(`base, []), (`mk, [phantom t (gap t)])])], base),
   -- the first makes no way for the second
   ("own_constructor_after_argument", fun T => let t := Expr.const T []
      [(T, [(`base, []), (`mk, [phantom t (gap t)]), (`mk2, [on t (gap t)])])], base)]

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
    let ax (n : Name) (t : Expr) := addDecl (.axiomDecl { name := n, levelParams := [], type := t, isUnsafe := false })
    let all (b : Expr) : Expr := .forallE `α ty b .default
    ax `gap (all (.bvar 0))
    ax `hole (all (tele [.bvar 0] nat))
    addDecl (.defnDecl { name := `on, levelParams := [], type := all (tele [.bvar 0] ty), value := .lam `α ty (.lam `x (.bvar 0) nat .default) .default, hints := .abbrev, safety := .safe })
    addDecl (.inductDecl [] 2 [{
      name := `Phantom, type := all (tele [.bvar 0] ty), ctors := [{ name := `Phantom.mk, type := all (tele [.bvar 0] (phantom (.bvar 1) (.bvar 0))) }]
      isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := true }] false)
    let mut names := #[]
    let mut fills : NameMap (Expr → Option Expr) := {}
    for (v, ts, fill) in vectors do
      let filled := (ts `T).map fun (n, cs) => (n, cs.map fun (c, fs) => (c, fs.map (·.replace (fill `T))))
      let ok := (← getEnv).toKernelEnv.addDecl {} (block filled) matches .ok _
      let n := Name.mkSimple ((if ok then "good_" else "bad_") ++ v)
      addDecl (block (ts n))
      fills := fills.insert n (fill n)
      names := names.push n.toString
    IO.FS.writeFile "names" ("\n".intercalate names.toList ++ "\n")
    let data ← mkModuleData (← getEnv)
    let constants := data.constants.map fun c => ((fills.find? c.name.getRoot).map (fillIn · c)).getD c
    saveModuleDataParts `vectors #[("vectors.olean", { data with constants })]
  discard <| act.toIO { fileName := "", fileMap := default } { env := env.setMainModule `vectors }

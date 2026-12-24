import CrossPolytope.MassBox
import CrossPolytope.Run.MassData

/-!
# `lake exe massrun`: the mass-box searches in compiled Lean

A cross-check of `MassBox.visit` against the C++ engine `verify/mass_bounds.hpp` (not a proof step; the
soundness of `visit` is `MassBox.visit_sound`). Node counts must agree with the C++ ones case by case:
`python3 scripts/lean_mass_data.py --check 9 --check 10 --check 17 --unlabelled`.

usage: `massrun SID (K | all | control) [THRESHOLD] [--unlabelled]`, SID ∈ {9, 10, 17}.
-/

open MassBox MassData

/-- The initial box: `L_r(A) = N` for every `A ⊇ S_r` (verify/pair_bounds.cpp, verify/stratum17.cpp). -/
def initBox (support : List Nat) : Array Int := Id.run do
  let mut l : Array Int := Array.replicate 64 0
  for r in [0, 1, 2, 3] do
    for m in List.range 16 do
      if m &&& support.getD r 0 = support.getD r 0 then
        l := l.setIfInBounds (16 * r + m) NN
  return l

/-- Strata 9, 10: a case `(split, a, b)`, index 4, norms ≤ 10. -/
def prob910 (tests : List (List Int)) (threshold : Int) (case : List Nat) : MProb × Array Int :=
  let part := 2 ^ case.getD 0 1 - 1
  let support := [15, 15, part, 15 - part]
  (mkProb 4 10 threshold [case.getD 1 0, case.getD 2 0, 0, 0] support tests, initBox support)

/-- Stratum 17: a mask of row 1, index 6, norms ≤ 12; labelled: the main-entry bounds of COMMON_FACET §7. -/
def prob17 (labelled : Bool) (threshold : Int) (mask : Nat) (control : Bool := false) : MProb × Array Int :=
  let l := initBox [15, 15, 15, 15]
  -- the negative control: the entries of the witness frame of det 15/16 (verify_stratum17.py, `control`)
  let l := if control then
      [0, 1, 2, 3].foldl (fun l r => [0, 1, 2, 3].foldl (fun l j =>
        raise l (16 * r + 2 ^ j) ((control17.getD r []).getD j 0 * NN / 8)) l) l
    else l
  let l := if labelled then
      ((((l.setIfInBounds 1 (NN / 2)).setIfInBounds (16 + 2) (3 * NN / 4)).setIfInBounds (32 + 4) (3 * NN / 8)).setIfInBounds
        (48 + 8) (3 * NN / 8))
    else l
  (mkProb 6 12 threshold [mask, 0, 0, 0] [15, 15, 15, 15] tests17, l)

def runOne (P : MProb × Array Int) : Bool × Nat := visit P.1 1000 P.2 0

def main (args : List String) : IO UInt32 := do
  let labelled := !args.contains "--unlabelled"
  let args := args.filter (· != "--unlabelled")
  let sid := (args.getD 0 "17").toNat!
  let which := args.getD 1 "all"
  let threshold : Int := (args.getD 2 "81").toNat!
  let cases : List (String × (MProb × Array Int)) :=
    if sid == 17 then
      let masks := if which == "control" then [0] else if labelled then [0, 2, 4, 6, 12, 14] else [0, 1, 3]
      masks.map fun m => (toString m, prob17 labelled threshold m (which == "control"))
    else
      let tests := if sid == 9 then tests9 else tests10
      let cs := if which == "control" then [if sid == 9 then control9 else control10]
        else if sid == 9 then cases9 else cases10
      cs.map fun c => (toString c, prob910 tests threshold c)
  let cases := if which == "all" || which == "control" then cases else
    match cases[which.toNat!]? with
    | some c => [c]
    | none => []
  let mut tot := 0
  let mut ok := true
  for (name, P) in cases do
    let (c, n) := runOne P
    IO.println s!"{sid} {name} {if c then "closed" else "unresolved"} {n}"
    tot := tot + n
    ok := ok && c
  IO.println s!"nodes {tot}"
  return if ok then 0 else 1

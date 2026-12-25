import CrossPolytope.D2Problems14

/-!
# `lake exe massrun`: the mass-box searches in compiled Lean

* `massrun facts SID K`: evaluates the conjunct `(runOne (prob910 tests9 81 c)).1` (resp. `tests10`, or
  `(runOne (prob17 81 m)).1`) of the run fact `fact9`/`fact10`/`fact17` (D2Problems.lean) for the `K`-th case `c`
  of `cases9`/`cases10` (resp. mask of `[0, 1, 3]`); `K = all` runs every case in turn.  Driver with resume and
  the C++ comparison: `python3 scripts/lean_mass_data.py --facts 9 --facts 10 --facts 17 --jobs 4`.
* `massrun SID (K | all | control) [THRESHOLD] [--unlabelled]`: the 6d cross-check against the C++ engine
  `verify/mass_bounds.hpp`, including the labelled stratum-17 boxes and the negative controls.
-/

open MassBox MassData

/-- Stratum 17 for the cross-check: labelled boxes (COMMON_FACET §7), and the negative control (the entries of
the witness frame of det 15/16, verify_stratum17.py). -/
def prob17x (labelled : Bool) (threshold : Int) (mask : Nat) (control : Bool) : MProb × Array Int :=
  let P := prob17 threshold mask
  let l := P.2
  let l := if control then
      [0, 1, 2, 3].foldl (fun l r => [0, 1, 2, 3].foldl (fun l j =>
        raise l (16 * r + 2 ^ j) ((control17.getD r []).getD j 0 * NN / 8)) l) l
    else l
  let l := if labelled then
      ((((l.setIfInBounds 1 (NN / 2)).setIfInBounds (16 + 2) (3 * NN / 4)).setIfInBounds (32 + 4) (3 * NN / 8)).setIfInBounds
        (48 + 8) (3 * NN / 8))
    else l
  (P.1, l)

/-- The conjuncts of `fact9`, `fact10`, `fact17`, named. -/
def factCases (sid : Nat) : List (String × (MProb × Array Int)) :=
  if sid == 17 then [0, 1, 3].map fun m => (toString m, prob17 81 m)
  else if sid == 9 then cases9.map fun c => (toString c, prob910 tests9 81 c)
  else cases10.map fun c => (toString c, prob910 tests10 81 c)

def pick (which : String) (cases : List (String × (MProb × Array Int))) : List (String × (MProb × Array Int)) :=
  if which == "all" || which == "control" then cases else
    match cases[which.toNat!]? with
    | some c => [c]
    | none => []

def report (sid : Nat) (cases : List (String × (MProb × Array Int))) : IO UInt32 := do
  let mut tot := 0
  let mut ok := true
  for (name, P) in cases do
    let (c, n) := runOne P
    IO.println s!"{sid} {name} {if c then "closed" else "unresolved"} {n}"
    tot := tot + n
    ok := ok && c
  IO.println s!"nodes {tot}"
  return if ok && !cases.isEmpty then 0 else 1

/-- Stratum 14: the conjuncts of `fact14`, named `a K` (𝓔₁) and `b K` (𝓔₂), in the order of the data. -/
def cases14 : List (String × (MProb × Array Int)) :=
  (cases14a.zipIdx.map fun (c, k) => (s!"a {k}", prob14 1 81 c)) ++
    (cases14b.zipIdx.map fun (c, k) => (s!"b {k}", prob14 2 81 c))

def report14 (cases : List (String × (MProb × Array Int))) : IO UInt32 := do
  let mut tot := 0
  let mut ok := true
  for (name, P) in cases do
    let (c, n) := runOne14 P
    IO.println s!"14 {name} {if c then "closed" else "unresolved"} {n}"
    tot := tot + n
    ok := ok && c
  IO.println s!"nodes {tot}"
  return if ok && !cases.isEmpty then 0 else 1

def main (args : List String) : IO UInt32 := do
  if args.head? == some "facts" && args.getD 1 "" == "14" then
    return ← report14 (pick (args.getD 2 "all") cases14)
  if args.head? == some "14" then
    -- `massrun 14 a` / `14 b` (all of 𝓔₁ / 𝓔₂), `14 control` (closes at 86, open at 87)
    match args.getD 1 "a" with
    | "control" =>
      let (c86, n86) := runOne14 (control14Box 86)
      let (c87, n87) := runOne14 (control14Box 87)
      IO.println s!"control14 86 {c86} {n86} 87 {c87} {n87}"
      return if c86 && !c87 then 0 else 1
    | part => return ← report14 (cases14.filter fun (name, _) => name.startsWith part)
  if args.head? == some "facts" then
    let sid := (args.getD 1 "17").toNat!
    return ← report sid (pick (args.getD 2 "all") (factCases sid))
  let labelled := !args.contains "--unlabelled"
  let args := args.filter (· != "--unlabelled")
  let sid := (args.getD 0 "17").toNat!
  let which := args.getD 1 "all"
  let threshold : Int := (args.getD 2 "81").toNat!
  let cases : List (String × (MProb × Array Int)) :=
    if sid == 17 then
      let masks := if which == "control" then [0] else if labelled then [0, 2, 4, 6, 12, 14] else [0, 1, 3]
      masks.map fun m => (toString m, prob17x labelled threshold m (which == "control"))
    else
      let tests := if sid == 9 then tests9 else tests10
      let cs := if which == "control" then [if sid == 9 then control9 else control10]
        else if sid == 9 then cases9 else cases10
      cs.map fun c => (toString c, prob910 tests threshold c)
  report sid (pick which cases)

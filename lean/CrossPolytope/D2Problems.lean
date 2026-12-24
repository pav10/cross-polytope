import CrossPolytope.MassBox
import CrossPolytope.D2Data

/-!
# The mass-box problems of strata 9, 10 and 17 (paper §5.6) and their run facts

`prob910` and `prob17` build the problems of Lemmas D2-comp910 and D2-comp17 from the generated data
(`D2Data.lean`, from verify/verify_pair_bounds.py and verify/verify_stratum17.py). The run facts `fact9`,
`fact10`, `fact17` are Bool terms; they are the Steps fields `run9`, `run10`, `run17` (Chain.lean), evaluated by
compiled Lean (`lake exe massrun facts`), [Lean+eval].
-/

namespace MassBox

open MassData

/-- The initial box: `L_r(A) = N` for every `A ⊇ S_r` (verify/pair_bounds.cpp, verify/stratum17.cpp). -/
def initBox (support : List Nat) : Array Int := Id.run do
  let mut l : Array Int := Array.replicate 64 0
  for r in [0, 1, 2, 3] do
    for m in List.range 16 do
      if m &&& support.getD r 0 = support.getD r 0 then
        l := l.setIfInBounds (16 * r + m) NN
  return l

/-- The supports of strata 9, 10 for `b = split`: rows 3, 4 on the columns `< b`, `≥ b`. -/
def supp910 (split : Nat) : List Nat := [15, 15, 2 ^ split - 1, 15 - (2 ^ split - 1)]

/-- Strata 9, 10: a case `(split, a, b)`, index 4, norms ≤ 10. -/
def prob910 (tests : List (List Int)) (threshold : Int) (case : List Nat) : MProb × Array Int :=
  (mkProb 4 10 threshold [case.getD 1 0, case.getD 2 0, 0, 0] (supp910 (case.getD 0 1)) tests,
    initBox (supp910 (case.getD 0 1)))

/-- Stratum 17: a mask of row 1, index 6, norms ≤ 12, all supports full (Lemma D2-comp17). -/
def prob17 (threshold : Int) (mask : Nat) : MProb × Array Int :=
  (mkProb 6 12 threshold [mask, 0, 0, 0] [15, 15, 15, 15] tests17, initBox [15, 15, 15, 15])

/-- One search, with fuel 1000 (the depth is at most 16 · 23). -/
def runOne (P : MProb × Array Int) : Bool × Nat := visit P.1 1000 P.2 0

/-- The run facts (Lemmas D2-comp910, D2-comp17). They are `noncomputable` only so that a compiled program
importing this module does not evaluate them at start-up (closed constants are initialised eagerly, ≈ 8.7 CPU-h);
`lake exe massrun facts` evaluates their conjuncts, the same terms, one per process. -/
noncomputable def fact9 : Bool := cases9.all fun c => (runOne (prob910 tests9 81 c)).1
noncomputable def fact10 : Bool := cases10.all fun c => (runOne (prob910 tests10 81 c)).1
noncomputable def fact17 : Bool := [0, 1, 3].all fun m => (runOne (prob17 81 m)).1

end MassBox

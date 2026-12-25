import CrossPolytope.MassAffine
import CrossPolytope.D2Problems

/-!
# The mass-box problems of stratum 14 (paper §5.6, Lemma D2-comp14) and the run fact

Mirror of `verify/stratum14_signs.cpp`: index `5`, norms ≤ 12, all supports full, the two cut tests
`((1,1,2,2), {σ})`, `((2,2,−1,−1), {τ})` first (σ = 1; τ = (1,−1,−1,−1) for 𝓔₁ (`split = 1`), (1,1,−1,−1) for 𝓔₂),
then the twelve tests `tests14`. The initial box of 𝓔₁ has `L₁({1}) = 11/6`, `L₂({1}) = 1/2`, `L₂({2,3,4}) = 4/3`.
The search is `visitA` with the affine rule `affine14`. Evaluated by `lake exe massrun facts 14`, [Lean+eval].
-/

namespace MassBox

open MassData

/-- The initial box of Lemma D2-comp14 (1), in the units `2²² L` (rounded down). -/
def box14a : Array Int :=
  (((initBox [15, 15, 15, 15]).setIfInBounds 1 (11 * NN / 12)).setIfInBounds (16 + 1) (NN / 4)).setIfInBounds
    (16 + 14) (2 * NN / 3)

/-- Stratum 14: `split ∈ {1, 2}` (𝓔₁ or 𝓔₂) and the sign masks of the four rows. -/
def prob14 (split : Nat) (threshold : Int) (signs : List Nat) : MProb × Array Int :=
  (⟨5, 12, signs, [15, 15, 15, 15], threshold,
    [mkCut 5 signs [1, 1, 2, 2] 0, mkCut 5 signs [2, 2, -1, -1] (if split = 1 then 14 else 12)] ++
      tests14.map (mkRule 5 signs [15, 15, 15, 15])⟩,
    if split = 1 then box14a else initBox [15, 15, 15, 15])

/-- One search of stratum 14, with fuel 1000. -/
def runOne14 (P : MProb × Array Int) : Bool × Nat :=
  visitA P.1 (affine14 P.1.signs P.1.rules P.1.idx P.1.threshold) 1000 P.2 0

/-- The run fact of Lemma D2-comp14 (`noncomputable` so that compiled programs do not evaluate it at start-up). -/
noncomputable def fact14 : Bool :=
  cases14a.all (fun c => (runOne14 (prob14 1 81 c)).1) && cases14b.all (fun c => (runOne14 (prob14 2 81 c)).1)

/-- The control L14(13/100) (verify_stratum14_signs.py): its frame in a box of width one, 𝓔₂-type cuts. -/
def control14Box (threshold : Int) : MProb × Array Int :=
  let P := prob14 2 threshold control14
  let l := (List.range 16).foldl (fun l k =>
    let i := 16 * (k / 4) + 2 ^ (k % 4)
    let n : Int := control14e.getD k 0
    (l.setIfInBounds i (n * NN / 400)).setIfInBounds (i ^^^ 15) ((400 - n) * NN / 400)) P.2
  (P.1, l)

end MassBox

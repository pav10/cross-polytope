import CrossPolytope.Frames

/-!
# Lemma B-facet (paper §5.3)

Let `X` be a frame of an admissible lattice `Λ`, with rows `X₁, …, X₄` and frame lattice `Γ`. If `Γ` contains a
vector `c` with `c₁, …, c₄ > 0` and `c₁ + ⋯ + c₄ = 1`, then there is `σ ∈ {±1}⁴` with `σ · Xᵢ = 2` for every `i`,
and so `σ · (aX) = 2(a₁ + ⋯ + a₄)` for every `a ∈ ℝ⁴`.
-/

open Matrix

namespace CrossPolytope

/-- `σ ∈ {±1}⁴`. -/
def IsSignVec (σ : V) : Prop := ∀ k, σ k = 1 ∨ σ k = -1

lemma IsSignVec.dot_le {σ : V} (hσ : IsSignVec σ) (x : V) : σ ⬝ᵥ x ≤ l1 x := by
  unfold dotProduct l1
  refine Finset.sum_le_sum fun k _ => ?_
  rcases hσ k with h | h <;> rw [h]
  · simpa using le_abs_self (x k)
  · simpa using neg_le_abs (x k)

/-- A supporting sign vector of `x`: `σ · x = ‖x‖`. -/
noncomputable def suppSign (x : V) : V := fun k => if 0 ≤ x k then 1 else -1

lemma suppSign_isSignVec (x : V) : IsSignVec (suppSign x) := fun k => by
  unfold suppSign; split_ifs <;> simp

lemma suppSign_dot (x : V) : suppSign x ⬝ᵥ x = l1 x := by
  unfold dotProduct l1 suppSign
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h; rw [abs_of_neg h]; ring

lemma dot_vecMul (σ a : V) (X : Mat) : σ ⬝ᵥ (a ᵥ* X) = ∑ i, a i * (σ ⬝ᵥ X i) := by
  rw [vecMul_eq_sum_rows, dotProduct_sum]
  simp [dotProduct_smul]

/-- **Lemma B-facet.** -/
theorem facet {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) {c : V} (hc : c ∈ frameLat B X)
    (hpos : ∀ i, 0 < c i) (hsum : ∑ i, c i = 1) :
    ∃ σ : V, IsSignVec σ ∧ (∀ i, σ ⬝ᵥ X i = 2) ∧ ∀ a : V, σ ⬝ᵥ (a ᵥ* X) = 2 * ∑ i, a i := by
  have hl1 : l1 c = 1 := by
    rw [← hsum]; unfold l1
    exact Finset.sum_congr rfl fun i _ => abs_of_pos (hpos i)
  have hv := frame_minVec hB hX hc hl1
  set σ := suppSign (c ᵥ* X)
  have hσ : IsSignVec σ := suppSign_isSignVec _
  have h2 : ∑ i, c i * (σ ⬝ᵥ X i) = 2 := by
    rw [← dot_vecMul, suppSign_dot, hv.2]
  have hle : ∀ i, σ ⬝ᵥ X i ≤ 2 := fun i => (hσ.dot_le (X i)).trans_eq (hX.2 i).2
  -- `∑ cᵢ (2 − σ · Xᵢ) = 0` with nonnegative terms
  have hzero : ∑ i, c i * (2 - σ ⬝ᵥ X i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h2, ← Finset.sum_mul, hsum]; ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hpos i).le (by linarith [hle i])).1 hzero
  have hrow : ∀ i, σ ⬝ᵥ X i = 2 := by
    intro i
    have := hterm i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hpos i).ne'
    · linarith
  refine ⟨σ, hσ, hrow, fun a => ?_⟩
  rw [dot_vecMul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hrow i, mul_comm]

end CrossPolytope

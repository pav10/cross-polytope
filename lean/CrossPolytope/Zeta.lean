import CrossPolytope.Basic

/-!
# The number `ζ`, the constant `D*` and the matrix `B(z)`

Paper §1, equation (1.2), and equation (3.?) `eq:Dplus`: `ζ` is the root of `z³ − 6z + 3` in `(1/2, 2/3)`,
`D* = (16 − 9ζ + 6ζ²)/16`, and `Λ_ζ = ℤ⁴ B(ζ)`.
-/

open Matrix

namespace CrossPolytope

/-- The cubic `z³ − 6z + 3`. -/
def cub (z : ℝ) : ℝ := z ^ 3 - 6 * z + 3

lemma cub_strictAntiOn : StrictAntiOn cub (Set.Icc (1 / 2) (2 / 3)) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  have h : cub a - cub b = (b - a) * (6 - (a ^ 2 + a * b + b ^ 2)) := by unfold cub; ring
  have h2 : a ^ 2 + a * b + b ^ 2 < 6 := by nlinarith
  have : 0 < (b - a) * (6 - (a ^ 2 + a * b + b ^ 2)) := mul_pos (by linarith) (by linarith)
  linarith

lemma exists_root : ∃ z ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3), cub z = 0 := by
  have hc : ContinuousOn cub (Set.Icc (1 / 2) (2 / 3)) := by
    unfold cub; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (cub (2 / 3)) (cub (1 / 2)) := by
    simp only [Set.mem_Icc, cub]; norm_num
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (by norm_num) hc h0
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hz0⟩
  · rintro rfl; norm_num [cub] at hz0
  · rintro rfl; norm_num [cub] at hz0

/-- `ζ = 0.5239763970…`, the root of `z³ − 6z + 3` in `(1/2, 2/3)`. -/
noncomputable def ζ : ℝ := exists_root.choose

lemma ζ_mem : ζ ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3) := exists_root.choose_spec.1

lemma cub_ζ : cub ζ = 0 := exists_root.choose_spec.2

lemma ζ_unique {z : ℝ} (hz : z ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3)) (h : cub z = 0) : z = ζ :=
  cub_strictAntiOn.injOn (Set.Ioo_subset_Icc_self hz) (Set.Ioo_subset_Icc_self ζ_mem)
    (h.trans cub_ζ.symm)

/-- A point of `[1/2, 2/3]` where the cubic is positive lies to the left of `ζ`. -/
lemma lt_ζ_of_cub_pos {z : ℝ} (hz : z ∈ Set.Icc (1 / 2 : ℝ) (2 / 3)) (h : 0 < cub z) : z < ζ := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := cub_strictAntiOn (Set.Ioo_subset_Icc_self ζ_mem) hz hlt
    rw [cub_ζ] at this; linarith
  · rw [← heq, cub_ζ] at h; exact lt_irrefl _ h

lemma ζ_lt_of_cub_neg {z : ℝ} (hz : z ∈ Set.Icc (1 / 2 : ℝ) (2 / 3)) (h : cub z < 0) : ζ < z := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := cub_strictAntiOn hz (Set.Ioo_subset_Icc_self ζ_mem) hlt
    rw [cub_ζ] at this; linarith
  · rw [heq, cub_ζ] at h; exact lt_irrefl _ h

/-- `523976/10⁶ < ζ < 131/250` (paper §3 and eq:Dplus). -/
lemma ζ_bounds : (523976 / 10 ^ 6 : ℝ) < ζ ∧ ζ < 131 / 250 := by
  constructor
  · exact lt_ζ_of_cub_pos (by norm_num) (by norm_num [cub])
  · exact ζ_lt_of_cub_neg (by norm_num) (by norm_num [cub])

/-- `D* = (16 − 9ζ + 6ζ²)/16 = 0.80822000090…`. -/
noncomputable def Dstar : ℝ := (16 - 9 * ζ + 6 * ζ ^ 2) / 16

/-- The window constant `D⁺ = 808221/10⁶`. -/
noncomputable def Dplus : ℝ := 808221 / 10 ^ 6

/-- Paper eq:Dplus: `D* < D⁺ < 81/100`. -/
lemma Dstar_lt_Dplus : Dstar < Dplus ∧ Dplus < 81 / 100 := by
  obtain ⟨h1, h2⟩ := ζ_bounds
  have hz := ζ_mem
  simp only [Set.mem_Ioo] at hz
  refine ⟨?_, by norm_num [Dplus]⟩
  unfold Dstar Dplus
  -- `z ↦ 16 − 9z + 6z²` is decreasing for `z < 3/4`, and its value at `523976/10⁶` is below `16 D⁺`.
  have : (16 - 9 * ζ + 6 * ζ ^ 2) - (16 - 9 * (523976 / 10 ^ 6) + 6 * (523976 / 10 ^ 6) ^ 2)
      = (ζ - 523976 / 10 ^ 6) * (6 * (ζ + 523976 / 10 ^ 6) - 9) := by ring
  have hneg : (ζ - 523976 / 10 ^ 6) * (6 * (ζ + 523976 / 10 ^ 6) - 9) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hval : (16 - 9 * (523976 / 10 ^ 6 : ℝ) + 6 * (523976 / 10 ^ 6) ^ 2) / 16 < 808221 / 10 ^ 6 := by
    norm_num
  have : (16 - 9 * ζ + 6 * ζ ^ 2) / 16 < (16 - 9 * (523976 / 10 ^ 6) + 6 * (523976 / 10 ^ 6) ^ 2) / 16 := by
    apply div_lt_div_of_pos_right _ (by norm_num); linarith
  linarith

lemma Dstar_pos : 0 < Dstar := by
  have hz := ζ_mem
  simp only [Set.mem_Ioo] at hz
  unfold Dstar; nlinarith

/-- The matrix `B(z)` of paper (1.2). -/
noncomputable def Bz (z : ℝ) : Mat :=
  (1 / 4 : ℝ) • !![2 - 2 * z, 2 + z, -2 - z, -2;
                   2 * z - 4, -2 * z, 2, -2;
                   -2 * z, -2 * z, 2 * z - 4, 4 - 2 * z;
                   2 - 2 * z, 2 + z, 2, 2 + z]

end CrossPolytope

namespace CrossPolytope

open Matrix

lemma det_Bz (z : ℝ) : (Bz z).det = z ^ 4 / 16 - 3 * z ^ 2 / 4 + 3 * z / 4 - 1 := by
  rw [Bz, det_smul, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  ring

/-- `det B(ζ) = −D*`, so `det Λ_ζ = D*` (paper §1). -/
theorem det_Bζ : (Bz ζ).det = -Dstar := by
  rw [det_Bz]
  have h := cub_ζ
  unfold cub at h
  unfold Dstar
  linear_combination (ζ / 16) * h

theorem abs_det_Bζ : |(Bz ζ).det| = Dstar := by
  rw [det_Bζ, abs_neg, abs_of_pos Dstar_pos]

end CrossPolytope

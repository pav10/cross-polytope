import CrossPolytope.Lattice

/-!
# Minkowski's bound `det Λ ≥ 2/3` (paper §2)

The interior `{‖x‖ < 2}` of `2C₄` is convex and symmetric, of volume `2⁴ · 2/3 = 32/3`, and contains no nonzero
point of an admissible lattice. Minkowski's convex body theorem (Mathlib) gives `2⁴ det Λ ≥ 32/3`.
-/

open Matrix MeasureTheory Module

namespace CrossPolytope

/-- The rows of an invertible matrix, as a basis of `ℝ⁴`. -/
noncomputable def rowBasis (B : Mat) (hB : B.det ≠ 0) : Basis (Fin 4) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rows_of_det_ne_zero hB) (by simp)

lemma rowBasis_apply (B : Mat) (hB : B.det ≠ 0) (i : Fin 4) : rowBasis B hB i = B i := by
  simp [rowBasis]; rfl

/-- The open ball `{‖x‖ < 2}` has volume `32/3`. -/
lemma volume_l1_lt_two : volume {x : V | l1 x < 2} = ENNReal.ofReal (32 / 3) := by
  have h := volume_sum_rpow_lt (ι := Fin 4) (p := 1) le_rfl 2
  have hs : {x : V | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) < 2} = {x : V | l1 x < 2} := by
    ext x; simp [l1]
  rw [hs] at h
  rw [h]
  have g2 : Real.Gamma (1 / 1 + 1) = 1 := by norm_num
  have g5 : Real.Gamma ((Fintype.card (Fin 4) : ℝ) / 1 + 1) = 24 := by
    have : ((Fintype.card (Fin 4) : ℝ) / 1 + 1) = ((4 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  rw [g2, g5, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma convex_l1_lt (r : ℝ) : Convex ℝ {x : V | l1 x < r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  calc l1 (a • x + b • y) ≤ l1 (a • x) + l1 (b • y) := l1_add_le _ _
    _ = a * l1 x + b * l1 y := by rw [l1_smul, l1_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < r := by
      rcases ha.lt_or_eq with ha' | ha'
      · have h1 := mul_lt_mul_of_pos_left hx ha'
        have h2 := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
        linarith
      · subst ha'; simp at hab; subst hab; simpa using hy

/-- **Minkowski's bound.** Every admissible lattice has determinant at least `2/3`. -/
theorem two_thirds_le_det {B : Mat} (hB : Admissible B) : 2 / 3 ≤ |B.det| := by
  by_contra hlt
  push Not at hlt
  set b := rowBasis B hB.1
  have fund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    have hsurj : Function.Surjective fun q : Fin 4 → ℤ =>
        (⟨∑ i, q i • b i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
          (Submodule.span ℤ (Set.range b)).toAddSubgroup) := by
      rintro ⟨x, hx⟩
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
      exact ⟨q, Subtype.ext hq⟩
    exact hsurj.countable
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ V < volume {x : V | l1 x < 2} := by
    rw [ZSpan.volume_fundamentalDomain, volume_l1_lt_two, finrank_fin_fun]
    have hb : (Matrix.of b) = B := by ext i j; simp [b, rowBasis_apply]
    rw [hb, show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  obtain ⟨⟨x, hxL⟩, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund
    (fun x hx => by simpa [l1_neg] using hx) (convex_l1_lt 2) hvol
  simp only [Set.mem_ofPred_eq] at hxs
  have hxL' : x ∈ Submodule.span ℤ (Set.range b) := hxL
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxL'
  have hx : x = toR q ᵥ* B := by
    rw [← hq]
    funext j
    simp [vecMul, dotProduct, toR, b, rowBasis_apply, Finset.sum_apply, zsmul_eq_mul]
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hx0
    ext1
    simp [hx, toR_zero]
  have := hB.2 q hq0
  rw [← hx] at this
  linarith

/-- `D_pack ≥ 2/3`. -/
theorem two_thirds_le_Dpack (hne : admDets.Nonempty) : 2 / 3 ≤ Dpack :=
  le_csInf hne fun _ ⟨_, hB, hd⟩ => hd ▸ two_thirds_le_det hB

end CrossPolytope

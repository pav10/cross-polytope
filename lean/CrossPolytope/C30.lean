import CrossPolytope.C30Core
import CrossPolytope.Axis

/-!
# Proposition C-30 (paper §5.4)

Step 1 and the normalisation. From a frame `Y` with frame lattice `Γ₃₀`: Lemma B-sign for `(0, 1, 1, 1)/3`, the
six vectors `v_{ijl}`, `w_{ijl}` of `Γ₃₀`, a change of the signs of the columns (rows `1, 2, 3` nonnegative) and a
permutation of the columns (the main coordinates of Step 2 on the diagonal) give a matrix `Z` with `H30 Z` and
`|det Z| = |det Y|`; `core30` does the rest.
-/

open Matrix

namespace CrossPolytope

/-! ## From `‖9 v X‖ ≥ 18` to the cost inequalities -/

lemma abs_sub_eq_min (P N : ℝ) : |P - N| = P + N - 2 * min P N := by
  rcases le_total P N with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

section cost

variable {Z : Mat} (hn : ∀ a, a ≠ 0 → ∀ k, 0 ≤ Z a k) (hs : ∀ a, a ≠ 0 → Z a 0 + Z a 1 + Z a 2 + Z a 3 = 2)
  (hnorm : |Z 0 0| + |Z 0 1| + |Z 0 2| + |Z 0 3| = 2)
include hn hs hnorm

lemma cV_of_l1 {i j l : Fin 4} (hT : Trip i j l)
    (h : 18 ≤ ∑ k, |3 * Z 0 k + Z i k + 4 * Z j k - 2 * Z l k|) :
    cV Z i j l 0 + cV Z i j l 1 + cV Z i j l 2 + cV Z i j l 3 ≤ 1 := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  have e : ∀ k, |3 * Z 0 k + Z i k + 4 * Z j k - 2 * Z l k| =
      Z i k + 4 * Z j k + 2 * Z l k + 3 * |Z 0 k| - 2 * cV Z i j l k := fun k => by
    obtain ⟨e1, e2, -⟩ := pp_nn (Z 0 k)
    rw [show 3 * Z 0 k + Z i k + 4 * Z j k - 2 * Z l k =
        (Z i k + 4 * Z j k + 3 * pp (Z 0 k)) - (2 * Z l k + 3 * nn (Z 0 k)) by linear_combination (-3) * e1,
      abs_sub_eq_min, cV]
    linear_combination 3 * e2
  rw [Fin.sum_univ_four, e, e, e, e] at h
  linarith [hs i hi, hs j hj, hs l hl]

lemma cW_of_l1 {i j l : Fin 4} (hT : Trip i j l)
    (h : 18 ≤ ∑ k, |3 * Z 0 k + Z i k - 5 * Z j k - 2 * Z l k|) :
    cW Z i j l 0 + cW Z i j l 1 + cW Z i j l 2 + cW Z i j l 3 ≤ 2 := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  have e : ∀ k, |3 * Z 0 k + Z i k - 5 * Z j k - 2 * Z l k| =
      Z i k + 5 * Z j k + 2 * Z l k + 3 * |Z 0 k| - 2 * cW Z i j l k := fun k => by
    obtain ⟨e1, e2, -⟩ := pp_nn (Z 0 k)
    rw [show 3 * Z 0 k + Z i k - 5 * Z j k - 2 * Z l k =
        (Z i k + 3 * pp (Z 0 k)) - (5 * Z j k + 2 * Z l k + 3 * nn (Z 0 k)) by linear_combination (-3) * e1,
      abs_sub_eq_min, cW]
    linear_combination 3 * e2
  rw [Fin.sum_univ_four, e, e, e, e] at h
  linarith [hs i hi, hs j hj, hs l hl]

end cost

/-! ## The normalisation of the columns -/

/-- The hypotheses on the frame `Y` after Step 1, before the normalisation. -/
structure Pre30 (Y : Mat) : Prop where
  sign : ∀ a b, a ≠ 0 → b ≠ 0 → ∀ k, 0 ≤ Y a k * Y b k
  row : ∀ a, ∑ k, |Y a k| = 2
  lV : ∀ i j l, Trip i j l → 18 ≤ ∑ k, |3 * Y 0 k + Y i k + 4 * Y j k - 2 * Y l k|
  lW : ∀ i j l, Trip i j l → 18 ≤ ∑ k, |3 * Y 0 k + Y i k - 5 * Y j k - 2 * Y l k|

/-- The sign of the column `k` of the rows `1, 2, 3`. -/
noncomputable def colSign (Y : Mat) (k : Fin 4) : ℝ := if Y 1 k < 0 ∨ Y 2 k < 0 ∨ Y 3 k < 0 then -1 else 1

lemma abs_colSign (Y : Mat) (k : Fin 4) : |colSign Y k| = 1 := by unfold colSign; split_ifs <;> simp

lemma abs_eq_of_mul {A B s : ℝ} (hs : |s| = 1) (h : A = B * s) : |A| = |B| := by
  rw [h, abs_mul, hs, mul_one]

lemma colSign_nonneg {Y : Mat} (h : Pre30 Y) {a : Fin 4} (ha : a ≠ 0) (k : Fin 4) : 0 ≤ Y a k * colSign Y k := by
  unfold colSign
  split_ifs with c
  · have : ∃ b, b ≠ 0 ∧ Y b k < 0 := by
      rcases c with c | c | c
      exacts [⟨1, by decide, c⟩, ⟨2, by decide, c⟩, ⟨3, by decide, c⟩]
    obtain ⟨b, hb, hbk⟩ := this
    have := h.sign a b ha hb k
    nlinarith
  · push Not at c
    obtain ⟨c1, c2, c3⟩ := c
    rcases fin4_cases a with rfl | rfl | rfl | rfl
    exacts [absurd rfl ha, by linarith, by linarith, by linarith]

lemma pre30_flip {Y : Mat} (h : Pre30 Y) : H30 (Y * diagonal (colSign Y)) := by
  set W := Y * diagonal (colSign Y)
  have hW : ∀ a k, W a k = Y a k * colSign Y k := fun a k => mul_diagonal _ _ _ _
  have habs : ∀ a k, |W a k| = |Y a k| := fun a k => by rw [hW, abs_mul, abs_colSign, mul_one]
  have hn : ∀ a, a ≠ 0 → ∀ k, 0 ≤ W a k := fun a ha k => by rw [hW]; exact colSign_nonneg h ha k
  have hs : ∀ a, a ≠ 0 → W a 0 + W a 1 + W a 2 + W a 3 = 2 := fun a ha => by
    have := h.row a
    rw [Fin.sum_univ_four, ← habs a 0, ← habs a 1, ← habs a 2, ← habs a 3, abs_of_nonneg (hn a ha 0),
      abs_of_nonneg (hn a ha 1), abs_of_nonneg (hn a ha 2), abs_of_nonneg (hn a ha 3)] at this
    exact this
  have hnorm : |W 0 0| + |W 0 1| + |W 0 2| + |W 0 3| = 2 := by
    have := h.row 0; rw [Fin.sum_univ_four] at this; rw [habs, habs, habs, habs]; exact this
  refine ⟨hn, hs, hnorm, fun i j l hT => cV_of_l1 hn hs hnorm hT ?_, fun i j l hT => cW_of_l1 hn hs hnorm hT ?_⟩
  · convert h.lV i j l hT using 2 with k
    simp only [hW]; exact abs_eq_of_mul (abs_colSign Y k) (by ring)
  · convert h.lW i j l hT using 2 with k
    simp only [hW]; exact abs_eq_of_mul (abs_colSign Y k) (by ring)

theorem exists_perm3 : ∀ k1 k2 k3 : Fin 4, k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
    ∃ σ : Equiv.Perm (Fin 4), σ 1 = k1 ∧ σ 2 = k2 ∧ σ 3 = k3 := by decide

lemma sum4_perm (σ : Equiv.Perm (Fin 4)) (g : Fin 4 → ℝ) :
    g (σ 0) + g (σ 1) + g (σ 2) + g (σ 3) = g 0 + g 1 + g 2 + g 3 := by
  have := Equiv.sum_comp σ g
  rwa [Fin.sum_univ_four, Fin.sum_univ_four] at this

lemma H30.perm {W : Mat} (h : H30 W) (σ : Equiv.Perm (Fin 4)) : H30 (W.submatrix id σ) where
  nonneg a ha k := h.nonneg a ha (σ k)
  rowsum a ha := by simp only [submatrix_apply, id]; rw [sum4_perm σ (W a)]; exact h.rowsum a ha
  norm := by simp only [submatrix_apply, id]; rw [sum4_perm σ (fun k => |W 0 k|)]; exact h.norm
  hV i j l hT := by
    have := h.hV i j l hT
    rw [← sum4_perm σ (cV W i j l)] at this
    exact this
  hW i j l hT := by
    have := h.hW i j l hT
    rw [← sum4_perm σ (cW W i j l)] at this
    exact this

/-- Steps 2–5 for a frame after Step 1. -/
theorem pre30_det {Y : Mat} (h : Pre30 Y) : 37 / 5 ≤ |Y.det| := by
  have hW := pre30_flip h
  set W := Y * diagonal (colSign Y)
  have hdW : |W.det| = |Y.det| := by
    rw [det_mul, det_diagonal, abs_mul, Finset.abs_prod]
    simp [abs_colSign]
  -- the main coordinates
  obtain ⟨k1, b1⟩ := big_entry hW trip312
  obtain ⟨k2, b2⟩ := big_entry hW trip123
  obtain ⟨k3, b3⟩ := big_entry hW trip231
  have d12 : k1 ≠ k2 := fun e => not_two_big hW trip312 k1 b1 (e ▸ b2)
  have d23 : k2 ≠ k3 := fun e => not_two_big hW trip123 k2 b2 (e ▸ b3)
  have d13 : k1 ≠ k3 := fun e => not_two_big hW trip231 k1 (e ▸ b3) b1
  obtain ⟨σ, s1, s2, s3⟩ := exists_perm3 k1 k2 k3 d12 d13 d23
  have hZ := hW.perm σ
  have hd : ∀ a, a ≠ 0 → 1 / 2 < (W.submatrix id σ) a a := fun a ha => by
    simp only [submatrix_apply, id]
    rcases fin4_cases a with rfl | rfl | rfl | rfl
    exacts [absurd rfl ha, s1 ▸ b1, s2 ▸ b2, s3 ▸ b3]
  have := core30 hZ hd
  rw [det_permute', abs_mul] at this
  have hsg : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> simp
  rwa [hsg, one_mul, hdW] at this

/-! ## Step 1 from the lattice -/

theorem c30_data :
    memOK 30 ![0, 3, 3, 3] = true ∧ memOK 30 ![3, 1, 4, -2] = true ∧ memOK 30 ![3, 1, -5, -2] = true ∧
    memOK 30 ![3, -2, 1, 4] = true ∧ memOK 30 ![3, -2, 1, -5] = true ∧ memOK 30 ![3, 4, -2, 1] = true ∧
    memOK 30 ![3, -5, -2, 1] = true ∧ stP 30 = 9 := by
  decide +kernel

lemma mem30 {r : Fin 4 → ℤ} (hr : memOK 30 r = true) : (9 : ℝ)⁻¹ • toR r ∈ stratumLat 30 := by
  simpa [c30_data.2.2.2.2.2.2.2] using memOK_sound hr

lemma l1_lat {B Y : Mat} (hB : Admissible B) (hY : IsFrame B Y) (he : frameLat B Y = stratumLat 30)
    {r : Fin 4 → ℤ} (hr : memOK 30 r = true) (h0 : r ≠ 0) : 18 ≤ l1 (toR r ᵥ* Y) := by
  have hv := mem30 hr
  rw [← he] at hv
  have hne : (9 : ℝ)⁻¹ • toR r ≠ 0 :=
    smul_ne_zero (by norm_num) fun h => h0 (toR_injective (h.trans toR_zero.symm))
  have := hB.two_le hv (vecMul_ne_zero hY.1 hne)
  rw [smul_vecMul, l1_smul] at this
  norm_num at this
  linarith

lemma l1_form {B Y : Mat} (hB : Admissible B) (hY : IsFrame B Y) (he : frameLat B Y = stratumLat 30)
    {r : Fin 4 → ℤ} (hr : memOK 30 r = true) (h0 : r ≠ 0) {g : Fin 4 → ℝ}
    (hg : ∀ k, (r 0 : ℝ) * Y 0 k + r 1 * Y 1 k + r 2 * Y 2 k + r 3 * Y 3 k = g k) : 18 ≤ ∑ k, |g k| := by
  refine (l1_lat hB hY he hr h0).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [← hg]; simp [vecMul, dotProduct, Fin.sum_univ_four, toR]

theorem pre30_of_frame {B Y : Mat} (hB : Admissible B) (hY : IsFrame B Y) (he : frameLat B Y = stratumLat 30) :
    Pre30 Y := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, -⟩ := c30_data
  refine ⟨fun a b ha hb k => ?_, fun a => (hY.2 a).2, fun i j l hT => ?_, fun i j l hT => ?_⟩
  · -- Lemma B-sign for `(0, 1, 1, 1)/3`
    have hc := mem30 m0
    rw [← he] at hc
    have h1 : l1 ((9 : ℝ)⁻¹ • toR ![0, 3, 3, 3]) = 1 := by
      simp [l1, Fin.sum_univ_four, toR]; norm_num
    have := B_sign hB hY hc h1 a b k
    have e : ∀ a, a ≠ 0 → ((9 : ℝ)⁻¹ • toR ![0, 3, 3, 3]) a = 1 / 3 := fun a ha => by
      rcases fin4_cases a with rfl | rfl | rfl | rfl
      · exact absurd rfl ha
      all_goals simp [toR]; norm_num
    rw [e a ha, e b hb] at this
    nlinarith
  · rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact l1_form hB hY he m1 (by decide) fun k => by simp; ring
    · exact l1_form hB hY he m3 (by decide) fun k => by simp; ring
    · exact l1_form hB hY he m5 (by decide) fun k => by simp; ring
  · rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact l1_form hB hY he m2 (by decide) fun k => by simp; ring
    · exact l1_form hB hY he m4 (by decide) fun k => by simp; ring
    · exact l1_form hB hY he m6 (by decide) fun k => by simp; ring

/-- **Proposition C-30** [Lean]: every admissible lattice with a frame in stratum `30` has determinant at least
`37/45`. -/
theorem prop_C30 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (hst : InStratum B X 30) :
    37 / 45 ≤ |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hd := abs_det_frame hB.1 hY he
  have := pre30_det (pre30_of_frame hB hY he)
  rw [hd, c30_data.2.2.2.2.2.2.2] at this
  norm_num at this
  linarith

end CrossPolytope

import CrossPolytope.StrataProof
import CrossPolytope.Minkowski

/-!
# Shared tools for the exclusions of Table 4 (paper §5.2–5.4)

* `inStratum_normal`: a frame in stratum `s` can be replaced by a frame with frame lattice exactly `Γ_s`;
* `abs_det_frame`: then `|det X| = p · |det B|`;
* `B_sign`, `B_disjoint` (Lemma B-sign);
* `planar_minkowski`: Minkowski's theorem for the `ℓ¹` norm in the plane.
-/

open Matrix MeasureTheory Module

namespace CrossPolytope

/-! ## Normalising the frame -/

lemma signedPerm_mul_row {σ : Equiv.Perm (Fin 4)} {s : Fin 4 → ℝ} (X : Mat) (i : Fin 4) :
    ((Matrix.of fun i j => if σ i = j then s i else 0 : Mat) * X) i = s i • X (σ i) := by
  funext k
  simp [Matrix.mul_apply, ite_mul, Finset.sum_ite_eq]

lemma IsSignedPerm.det_ne_zero {P : Mat} (hP : IsSignedPerm P) : P.det ≠ 0 := by
  intro h; have := hP.abs_det; rw [h, abs_zero] at this; norm_num at this

/-- A frame in stratum `s` gives a frame whose frame lattice is exactly `Γ_s`. -/
theorem inStratum_normal {B X : Mat} {s : Fin 39} (hX : IsFrame B X) (h : InStratum B X s) :
    ∃ Y, IsFrame B Y ∧ frameLat B Y = stratumLat s := by
  obtain ⟨P, hP, he⟩ := h
  have hP0 := hP.det_ne_zero
  refine ⟨P * X, ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [det_mul]; exact mul_ne_zero hP0 hX.1
  · obtain ⟨σ, t, ht, rfl⟩ := hP
    rw [signedPerm_mul_row]
    obtain ⟨hl, hn⟩ := hX.2 (σ i)
    rcases ht i with h | h <;> rw [h]
    · simpa using hX.2 (σ i)
    · refine ⟨by simpa using neg_mem_lat hl, ?_⟩
      rw [l1_smul, hn]; norm_num
  · ext c
    change c ᵥ* (P * X) ∈ lat B ↔ c ∈ stratumLat s
    rw [← vecMul_vecMul]
    change c ᵥ* P ∈ frameLat B X ↔ _
    rw [he]
    constructor
    · rintro ⟨d, hd, hdc⟩
      rwa [← vecMul_injective hP0 hdc]
    · intro hc; exact ⟨c, hc, rfl⟩

/-! ## The determinant -/

lemma intLat_eq_lat {U : IMat} (hU : (U.map (Int.cast : ℤ → ℝ)).det ≠ 0) :
    intLat U = lat (U.map (Int.cast : ℤ → ℝ))⁻¹ := by
  ext c
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, by simp only; rw [← hq]; exact vecMul_vecMul_inv hU c⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, vecMul_inv_vecMul hU _⟩

lemma stH_det (s : Fin 39) : (stH s).det = (stP s : ℤ) := by
  rw [det_of_isLowerTriangular _ (fun i j h => (stH_lower s).1 i j h), Fin.prod_univ_four, (stH_lower s).2]

/-- If the frame lattice of `X` is `Γ_s`, then `|det X| = p |det B|`. -/
theorem abs_det_frame {B X : Mat} {s : Fin 39} (hB : B.det ≠ 0) (hX : IsFrame B X)
    (he : frameLat B X = stratumLat s) : |X.det| = (stP s : ℝ) * |B.det| := by
  obtain ⟨U, hdet, hU⟩ := frameLat_eq_intLat hB hX
  have hU0 : (U.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]; intro h; apply hX.1; rw [hdet, h, zero_mul]
  have hp : (0 : ℝ) < stP s := by exact_mod_cast (strata_cert s).1
  have hH0 : ((stH s).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det, stH_det]; exact_mod_cast hp.ne'
  have e : lat (U.map (Int.cast : ℤ → ℝ))⁻¹ = lat ((stH s).map (Int.cast : ℤ → ℝ))⁻¹ := by
    rw [← intLat_eq_lat hU0, ← intLat_eq_lat hH0, ← hU, he, stratumLat_eq]; rfl
  have hinv0 : ((U.map (Int.cast : ℤ → ℝ))⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hU0
  have := abs_det_eq_of_lat_eq hinv0 e
  rw [det_nonsing_inv, det_nonsing_inv] at this
  simp only [Ring.inverse_eq_inv', abs_inv, _root_.inv_inj, ← Int.cast_det, stH_det] at this
  rw [hdet, abs_mul, this]
  push_cast
  rw [abs_of_pos hp]

/-! ## Lemma B-sign -/

lemma abs_sum_eq {a : Fin 4 → ℝ} (h : |∑ i, a i| = ∑ i, |a i|) (i j : Fin 4) : 0 ≤ a i * a j := by
  have key : ∀ b : Fin 4 → ℝ, ∑ i, b i = ∑ i, |b i| → ∀ i, 0 ≤ b i := by
    intro b hb i
    have h0 : ∑ i, (|b i| - b i) = 0 := by rw [Finset.sum_sub_distrib, hb, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (le_abs_self (b i))).1 h0 i
      (Finset.mem_univ _)
    have := abs_nonneg (b i)
    linarith
  rcases le_total 0 (∑ i, a i) with hs | hs
  · rw [abs_of_nonneg hs] at h
    exact mul_nonneg (key a h i) (key a h j)
  · rw [abs_of_nonpos hs] at h
    have hn := key (-a) (by simp only [Pi.neg_apply, abs_neg, Finset.sum_neg_distrib]; exact h)
    have := mul_nonneg (hn i) (hn j)
    simpa using this

/-- **Lemma B-sign** [Lean]: for `c ∈ Γ` with `‖c‖ = 1`, the numbers `cᵢ Xᵢₖ` have a common sign for each `k`. -/
theorem B_sign {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) {c : V} (hc : c ∈ frameLat B X)
    (h1 : l1 c = 1) (i j k : Fin 4) : 0 ≤ (c i * X i k) * (c j * X j k) := by
  have hv := frame_minVec hB hX hc h1
  have hk : ∀ k, |∑ i, c i * X i k| ≤ ∑ i, |c i * X i k| := fun k => Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ k, ∑ i, |c i * X i k| = 2 := by
    rw [Finset.sum_comm]
    simp_rw [abs_mul, ← Finset.mul_sum]
    have : ∀ i, ∑ k, |X i k| = 2 := fun i => (hX.2 i).2
    simp_rw [this, ← Finset.sum_mul]
    change l1 c * 2 = 2
    rw [h1, one_mul]
  have hcol : ∑ k, |∑ i, c i * X i k| = 2 := hv.2
  have hz : ∑ k, (∑ i, |c i * X i k| - |∑ i, c i * X i k|) = 0 := by
    rw [Finset.sum_sub_distrib, htot, hcol, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (hk k)).1 hz k (Finset.mem_univ _)
  exact abs_sum_eq (a := fun i => c i * X i k) (by linarith) i j

/-- Lemma B-sign, second part: two witnesses of opposite signs force disjoint supports. -/
theorem B_disjoint {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) {c d : V}
    (hc : c ∈ frameLat B X) (hc1 : l1 c = 1) (hd : d ∈ frameLat B X) (hd1 : l1 d = 1) {i j : Fin 4}
    (hpos : 0 < c i * c j) (hneg : d i * d j < 0) (k : Fin 4) : X i k * X j k = 0 := by
  have h1 := B_sign hB hX hc hc1 i j k
  have h2 := B_sign hB hX hd hd1 i j k
  rw [show (c i * X i k) * (c j * X j k) = (c i * c j) * (X i k * X j k) by ring] at h1
  rw [show (d i * X i k) * (d j * X j k) = (d i * d j) * (X i k * X j k) by ring] at h2
  have hx : 0 ≤ X i k * X j k := (mul_nonneg_iff_of_pos_left hpos).1 h1
  exact le_antisymm (by nlinarith) hx

/-! ## Minkowski's theorem in the plane -/

/-- The plane `ℝ²`. -/
abbrev V2 := Fin 2 → ℝ

lemma volume_l1_lt_plane (r : ℝ) (hr : 0 < r) :
    volume {x : V2 | ∑ i, |x i| < r} = ENNReal.ofReal (2 * r ^ 2) := by
  have h := volume_sum_rpow_lt (ι := Fin 2) (p := 1) le_rfl r
  have hs : {x : V2 | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) < r} = {x : V2 | ∑ i, |x i| < r} := by
    ext x; simp
  rw [hs] at h
  rw [h]
  have g2 : Real.Gamma (1 / 1 + 1) = 1 := by norm_num
  have g3 : Real.Gamma ((Fintype.card (Fin 2) : ℝ) / 1 + 1) = 2 := by
    have : ((Fintype.card (Fin 2) : ℝ) / 1 + 1) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  rw [g2, g3, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma convex_l1_lt_plane (r : ℝ) : Convex ℝ {x : V2 | ∑ i, |x i| < r} := by
  have hf : ConvexOn ℝ Set.univ fun x : V2 => ∑ i, |x i| := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  simpa using hf.convex_lt r

/-- **Minkowski's theorem in the plane**: if `‖qM‖₁ ≥ r` for every nonzero `q ∈ ℤ²`, then `|det M| ≥ r²/2`. -/
theorem planar_minkowski {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ q : Fin 2 → ℤ, q ≠ 0 → r ≤ ∑ k, |((fun i => (q i : ℝ)) ᵥ* M) k|) : r ^ 2 / 2 ≤ |M.det| := by
  by_contra hlt
  push Not at hlt
  set b : Basis (Fin 2) ℝ V2 :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rows_of_det_ne_zero hM) (by simp)
  have hb_apply : ∀ i, b i = M i := fun i => by simp [b]; rfl
  have fund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    have hsurj : Function.Surjective fun q : Fin 2 → ℤ =>
        (⟨∑ i, q i • b i, Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
          (Submodule.span ℤ (Set.range b)).toAddSubgroup) := by
      rintro ⟨x, hx⟩
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
      exact ⟨q, Subtype.ext hq⟩
    exact hsurj.countable
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ V2 < volume {x : V2 | ∑ i, |x i| < r} := by
    rw [ZSpan.volume_fundamentalDomain, volume_l1_lt_plane r hr, finrank_fin_fun]
    have hb : (Matrix.of b) = M := by ext i j; simp [hb_apply]
    rw [hb, show (2 : ENNReal) ^ 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨⟨x, hxL⟩, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund
    (fun x hx => by simpa using hx) (convex_l1_lt_plane r) hvol
  simp only [Set.mem_ofPred_eq] at hxs
  have hxL' : x ∈ Submodule.span ℤ (Set.range b) := hxL
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxL'
  have hx : x = (fun i => (q i : ℝ)) ᵥ* M := by
    rw [← hq]
    funext j
    simp [vecMul, dotProduct, hb_apply, Finset.sum_apply, zsmul_eq_mul, Fin.sum_univ_two]
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hx0
    ext1
    change x = 0
    rw [hx]
    exact zero_vecMul M
  have := h q hq0
  rw [← hx] at this
  linarith

end CrossPolytope

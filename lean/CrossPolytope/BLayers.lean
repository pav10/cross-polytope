import CrossPolytope.Slice
import CrossPolytope.Layers
import CrossPolytope.Forced

/-!
# Propositions B-layer and B-layers (paper §5.3)

If `σ · Λ ⊂ 2ℤ` for a sign vector `σ`, the cylinder `K_σ = {x | |σ·x| < 2, ‖x − (σ·x/4)σ‖ < 2}` contains no
nonzero point of an admissible `Λ`: such a point has `σ·v = 0`, so `‖v‖ < 2`. `K_σ` is convex and symmetric, of
volume at least `4 · 10/3` (Lemma B-section), and Minkowski's theorem gives `det Λ ≥ 40/3 / 16 = 5/6`. This is the
paper's argument, with Minkowski applied to the cylinder in `ℝ⁴` in place of `Λ ∩ H` in `H`.
-/

open Matrix MeasureTheory Module

namespace CrossPolytope

/-! ## Minkowski's theorem for a general body -/

/-- **Minkowski's convex body theorem** for `ℤ⁴B`. -/
theorem exists_lat_mem {B : Mat} (hB : B.det ≠ 0) {K : Set V} (hsym : ∀ x ∈ K, -x ∈ K) (hK : Convex ℝ K)
    (hvol : ENNReal.ofReal (16 * |B.det|) < volume K) : ∃ q : Fin 4 → ℤ, q ≠ 0 ∧ toR q ᵥ* B ∈ K := by
  set b := rowBasis B hB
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
  have hv : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ V < volume K := by
    rw [ZSpan.volume_fundamentalDomain, finrank_fin_fun]
    have hb : (Matrix.of b) = B := by ext i j; simp [b, rowBasis_apply]
    rw [hb, show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_comm]
    exact hvol
  obtain ⟨⟨x, hxL⟩, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsym hK hv
  have hxL' : x ∈ Submodule.span ℤ (Set.range b) := hxL
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxL'
  have hx : x = toR q ᵥ* B := by
    rw [← hq]
    funext j
    simp [vecMul, dotProduct, toR, b, rowBasis_apply, Finset.sum_apply, zsmul_eq_mul]
  refine ⟨q, ?_, hx ▸ hxs⟩
  rintro rfl
  apply hx0
  ext1
  simp [hx, toR_zero]

/-! ## The cylinder -/

/-- `K_σ = {x | |σ·x| < 2, ‖x − (σ·x/4)σ‖ < 2}`. -/
def cyl (σ : V) : Set V := {x | |σ ⬝ᵥ x| < 2 ∧ l1 (x - (σ ⬝ᵥ x / 4) • σ) < 2}

/-- The product `(−2, 2) × S`, with the interval in the last coordinate. -/
def prism : Set V := {z | |z 3| < 2 ∧ (fun j : Fin 3 => z (Fin.castSucc j)) ∈ slice}

lemma volume_prism : ENNReal.ofReal (40 / 3) ≤ volume prism := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) (Fin.last 3)
  have hS : MeasurableSet (Set.Ioo (-2 : ℝ) 2 ×ˢ slice) := measurableSet_Ioo.prod isOpen_slice.measurableSet
  have he : prism = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)) ⁻¹'
      (Set.Ioo (-2 : ℝ) 2 ×ˢ slice) := by
    ext z
    simp only [prism, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, abs_lt,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    rfl
  rw [he, show (volume : Measure V) = Measure.pi fun _ => volume from rfl, hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ioo]
  calc ENNReal.ofReal (40 / 3) = ENNReal.ofReal (2 - -2) * ENNReal.ofReal (10 / 3) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := mul_le_mul_right volume_slice _

/-- The linear map `x ↦ (u₀ − t/4, u₁ − t/4, u₂ − t/4, t)` with `u = σ ⊙ x`, `t = σ · x`. -/
noncomputable def cylL : Mat :=
  !![3 / 4, -1 / 4, -1 / 4, -1 / 4; -1 / 4, 3 / 4, -1 / 4, -1 / 4; -1 / 4, -1 / 4, 3 / 4, -1 / 4; 1, 1, 1, 1]

noncomputable def cylMap (σ : V) : Mat := cylL * diagonal σ

lemma det_cylL : cylL.det = 1 := by
  rw [cylL]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have e1 : ((1 : Fin 4).succAbove 2 : Fin 4) = 3 := rfl
  have e2 : ((2 : Fin 4).succAbove 2 : Fin 4) = 3 := rfl
  have e3 : ((3 : Fin 4).succAbove 2 : Fin 4) = 2 := rfl
  rw [e1, e2, e3]
  norm_num

lemma abs_det_cylMap {σ : V} (hσ : IsSignVec σ) : |(cylMap σ).det| = 1 := by
  rw [cylMap, det_mul, det_diagonal, abs_mul, Finset.abs_prod, det_cylL]
  have h1 : ∏ i, |σ i| = 1 := Finset.prod_eq_one fun i _ => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  rw [h1]; norm_num

lemma cylMap_mulVec (σ x : V) (i : Fin 4) : (cylMap σ *ᵥ x) i = ∑ j, cylL i j * (σ j * x j) := by
  simp [cylMap, mulVec, dotProduct, mul_diagonal, mul_assoc]

lemma cylMap_sub {σ : V} (hσ : IsSignVec σ) : (fun x => cylMap σ *ᵥ x) ⁻¹' prism ⊆ cyl σ := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have ht : (cylMap σ *ᵥ x) 3 = σ ⬝ᵥ x := by
    rw [cylMap_mulVec]; simp [cylL, dotProduct, Fin.sum_univ_four]
  refine ⟨ht ▸ h1, ?_⟩
  change l1 (phi _) < 2 at h2
  convert h2 using 1
  have hsq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  have key : ∀ i, |(phi fun j : Fin 3 => (cylMap σ *ᵥ x) (Fin.castSucc j)) i| =
      |(x - (σ ⬝ᵥ x / 4) • σ) i| := by
    intro i
    have e : (phi fun j : Fin 3 => (cylMap σ *ᵥ x) (Fin.castSucc j)) i = σ i * (x - (σ ⬝ᵥ x / 4) • σ) i := by
      have := hsq i
      fin_cases i <;> simp [phi, cylMap_mulVec, cylL, dotProduct, Fin.sum_univ_four] at this ⊢ <;>
        linear_combination ((σ 0 * x 0 + σ 1 * x 1 + σ 2 * x 2 + σ 3 * x 3) / 4) * this
    rw [e, abs_mul]
    rcases hσ i with h | h <;> rw [h] <;> simp
  unfold l1
  exact (Finset.sum_congr rfl fun i _ => key i).symm

lemma volume_cyl {σ : V} (hσ : IsSignVec σ) : ENNReal.ofReal (40 / 3) ≤ volume (cyl σ) := by
  have hd : LinearMap.det (Matrix.mulVecLin (cylMap σ)) ≠ 0 := by
    rw [Matrix.det_mulVecLin]; intro h; have := abs_det_cylMap hσ; rw [h] at this; simp at this
  have := Measure.addHaar_preimage_linearMap volume hd prism
  rw [Matrix.det_mulVecLin, abs_inv, abs_det_cylMap hσ, inv_one, ENNReal.ofReal_one, one_mul] at this
  calc ENNReal.ofReal (40 / 3) ≤ volume prism := volume_prism
    _ = volume ((fun x => cylMap σ *ᵥ x) ⁻¹' prism) := this.symm
    _ ≤ _ := measure_mono (cylMap_sub hσ)

lemma convexOn_l1 : ConvexOn ℝ Set.univ l1 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  unfold l1
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- `x ↦ σ · x`. -/
def dotL (σ : V) : V →ₗ[ℝ] ℝ where
  toFun x := σ ⬝ᵥ x
  map_add' x y := dotProduct_add σ x y
  map_smul' c x := by simp [dotProduct_smul]

/-- `x ↦ x − (σ·x/4)σ`. -/
noncomputable def projL (σ : V) : V →ₗ[ℝ] V where
  toFun x := x - (σ ⬝ᵥ x / 4) • σ
  map_add' x y := by simp only [dotProduct_add, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

lemma convex_cyl (σ : V) : Convex ℝ (cyl σ) := by
  have h1 : Convex ℝ {x : V | |σ ⬝ᵥ x| < 2} := by
    have := (convex_Ioo (-2 : ℝ) 2).linear_preimage (dotL σ)
    convert this using 1
    ext x; simp [dotL, abs_lt]
  have h2 : Convex ℝ {x : V | l1 (x - (σ ⬝ᵥ x / 4) • σ) < 2} := by
    have := (convexOn_l1.comp_linearMap (projL σ)).convex_lt 2
    convert this using 1
    ext x; simp [projL]
  exact h1.inter h2

lemma neg_mem_cyl {σ x : V} (hx : x ∈ cyl σ) : -x ∈ cyl σ := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨by rwa [dotProduct_neg, abs_neg], ?_⟩
  rw [dotProduct_neg, neg_div, neg_smul, sub_neg_eq_add, ← l1_neg]
  convert h2 using 2
  abel

/-! ## Proposition B-layer -/

/-- **Proposition B-layer** [Lean]: if `σ · Λ ⊂ 2ℤ` for a sign vector `σ`, then `det Λ ≥ 5/6`. -/
theorem B_layer {B : Mat} (hB : Admissible B) {σ : V} (hσ : IsSignVec σ)
    (hev : ∀ v ∈ lat B, ∃ n : ℤ, σ ⬝ᵥ v = 2 * n) : 5 / 6 ≤ |B.det| := by
  by_contra hlt
  push Not at hlt
  have hvol : ENNReal.ofReal (16 * |B.det|) < volume (cyl σ) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)) (volume_cyl hσ)
  obtain ⟨q, hq0, hq⟩ := exists_lat_mem hB.1 (fun x hx => neg_mem_cyl hx) (convex_cyl σ) hvol
  obtain ⟨n, hn⟩ := hev _ ⟨q, rfl⟩
  have h1 := hq.1
  rw [hn] at h1
  have hn0 : n = 0 := by
    have : |(n : ℝ)| < 1 := by rw [abs_mul] at h1; norm_num at h1; linarith
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  have h2 := hq.2
  rw [hn, hn0] at h2
  simp at h2
  linarith [hB.2 q hq0]

/-! ## Proposition B-layers -/

/-- `H w`, written out. -/
def mv4 (H : Matrix (Fin 4) (Fin 4) ℤ) (w : Fin 4 → ℤ) (i : Fin 4) : ℤ :=
  H i 0 * w 0 + H i 1 * w 1 + H i 2 * w 2 + H i 3 * w 3

/-- The strata of Proposition B-layers. -/
def layerStrata : Finset (Fin 39) := {12, 13, 16, 18, 19, 28, 31}

def layerOK (s : Fin 39) : Bool :=
  okVec s (layerR s) && decide (∀ i, 0 < layerR s i) && decide (∀ i, mv4 (stH s) (layerW s) i = 1)

theorem layerOK_all : ∀ s ∈ layerStrata, layerOK s = true := by decide +kernel

/-- `∑ cᵢ ∈ ℤ` for `c ∈ Γ_s`. -/
lemma sum_int {s : Fin 39} (h : ∀ i, mv4 (stH s) (layerW s) i = 1) {c : V} (hc : c ∈ stratumLat s) :
    ∃ n : ℤ, ∑ i, c i = n := by
  rw [stratumLat_eq] at hc
  obtain ⟨q, hq⟩ := hc
  refine ⟨∑ k, q k * layerW s k, ?_⟩
  have hw : ∀ i, ∑ k, ((stH s i k : ℤ) : ℝ) * (layerW s k : ℝ) = 1 := fun i => by
    have := h i
    simp only [mv4] at this
    rw [Fin.sum_univ_four]; exact_mod_cast this
  calc ∑ i, c i = ∑ i, c i * ∑ k, ((stH s i k : ℤ) : ℝ) * (layerW s k : ℝ) := by simp [hw]
    _ = ∑ k, (c ᵥ* (stH s).map (Int.cast : ℤ → ℝ)) k * (layerW s k : ℝ) := by
        simp only [vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hq]; push_cast; simp [toR]

/-- **Proposition B-layers** [Lean]. -/
theorem prop_B_layers {s : Fin 39} (hs : s ∈ layerStrata) {B X : Mat} (hB : Admissible B) (hX : IsFrame B X)
    (hst : InStratum B X s) : 5 / 6 ≤ |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have h := layerOK_all s hs
  simp only [layerOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hpos⟩, hw⟩ := h
  obtain ⟨hc, hc1⟩ := okVec_sound hok
  have hp : (0 : ℝ) < stP s := by exact_mod_cast (strata_cert s).1
  have cpos : ∀ i, 0 < ((stP s : ℝ)⁻¹ • toR (layerR s)) i := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, toR]
    exact mul_pos (inv_pos.2 hp) (by exact_mod_cast hpos i)
  have csum : ∑ i, ((stP s : ℝ)⁻¹ • toR (layerR s)) i = 1 := by
    rw [← hc1]; unfold l1; exact Finset.sum_congr rfl fun i _ => (abs_of_pos (cpos i)).symm
  obtain ⟨σ, hσ, -, hdot⟩ := facet hB hY (he ▸ hc) cpos csum
  refine B_layer hB hσ fun v hv => ?_
  have hYv : v ᵥ* Y⁻¹ ∈ frameLat B Y := by
    change v ᵥ* Y⁻¹ ᵥ* Y ∈ lat B
    rwa [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hY.1), vecMul_one]
  obtain ⟨n, hn⟩ := sum_int hw (he ▸ hYv)
  refine ⟨n, ?_⟩
  have := hdot (v ᵥ* Y⁻¹)
  rwa [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hY.1), vecMul_one, hn] at this

end CrossPolytope

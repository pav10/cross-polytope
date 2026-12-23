import CrossPolytope.Frames
import CrossPolytope.Layers

/-!
# Local minima and perfection (paper §2)

* `opNorm H = max_{x ≠ 0} ‖xH‖ / ‖x‖`, the operator norm of `x ↦ xH` for `‖·‖ = ℓ¹`; it equals the largest
  `ℓ¹` norm of a row of `H`, which we take as its definition (`l1_vecMul_le_opNorm` is the inequality used).
* `IsLocalMin B`: `ℤ⁴B` is admissible and `|det B'| ≥ |det B|` for every admissible `ℤ⁴B'` with
  `‖B' − B‖ < ε`.
* **Lemma gap**: `‖qB'‖ > 2` for every `B'` near `B` and every nonzero `q` with `qB` not minimal.
* **Proposition perfection**: if `H = BT` with `T` symmetric keeps every minimal vector on a supporting facet
  (`σ_q · (qH) = 0`), then `T = 0`. Consequently the functionals `ℓ_q` have rank at least `10`, there are at least
  `10` pairs of minimal vectors, and the minimal vectors span `ℝ⁴`.

The proof of perfection differs from the paper's in one step: instead of the second-order expansion of
`det(I + tT)`, we diagonalise `T` (Mathlib's spectral theorem) and use `∏ (1 + tλᵢ) < exp(t tr T) ≤ 1` for a
small `t` with `t tr T ≤ 0`, which holds since `1 + x < eˣ` for `x ≠ 0`.
-/

open Matrix

namespace CrossPolytope

/-! ## The operator norm and local minima -/

/-- The operator norm of `x ↦ xH` with respect to `‖·‖ = ℓ¹`: the largest `ℓ¹` norm of a row. -/
noncomputable def opNorm (H : Mat) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => l1 (H i)

lemma l1_row_le_opNorm (H : Mat) (i : Fin 4) : l1 (H i) ≤ opNorm H :=
  Finset.le_sup' (fun i => l1 (H i)) (Finset.mem_univ i)

lemma opNorm_nonneg (H : Mat) : 0 ≤ opNorm H := (l1_nonneg _).trans (l1_row_le_opNorm H 0)

lemma l1_vecMul_le_opNorm (x : V) (H : Mat) : l1 (x ᵥ* H) ≤ l1 x * opNorm H := by
  calc l1 (x ᵥ* H) ≤ ∑ i, |x i| * l1 (H i) := l1_vecMul_le x H
    _ ≤ ∑ i, |x i| * opNorm H := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (l1_row_le_opNorm H i) (abs_nonneg _)
    _ = l1 x * opNorm H := by rw [← Finset.sum_mul]; rfl

/-- `opNorm` is the operator norm: `‖xH‖ ≤ ‖x‖ ‖H‖`, with equality for `x = eᵢ`. -/
lemma opNorm_isLeast (H : Mat) :
    (∀ x : V, l1 (x ᵥ* H) ≤ l1 x * opNorm H) ∧ ∃ i : Fin 4, l1 (H i) = opNorm H := by
  refine ⟨fun x => l1_vecMul_le_opNorm x H, ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => l1 (H i)
  exact ⟨i, hi.symm⟩

lemma opNorm_smul_le (t : ℝ) (H : Mat) : opNorm (t • H) ≤ |t| * opNorm H :=
  Finset.sup'_le _ _ fun i _ => by
    have : (t • H) i = t • H i := rfl
    rw [this, l1_smul]
    exact mul_le_mul_of_nonneg_left (l1_row_le_opNorm H i) (abs_nonneg _)

/-- `ℤ⁴B` is a local minimum of the determinant on the space of admissible lattices (paper §2). -/
def IsLocalMin (B : Mat) : Prop :=
  Admissible B ∧ ∃ ε > 0, ∀ B' : Mat, opNorm (B' - B) < ε → Admissible B' → |B.det| ≤ |B'.det|

/-- A minimiser is a local minimum. -/
lemma isLocalMin_of_minimiser {B : Mat} (hB : Admissible B) (h : |B.det| = Dpack) : IsLocalMin B :=
  ⟨hB, 1, one_pos, fun _ _ hB' => h ▸ Dpack_le hB'⟩

/-! ## Lemma gap -/

theorem lat_ball_finite {B : Mat} (hB : B.det ≠ 0) (R : ℝ) : {v | v ∈ lat B ∧ l1 v ≤ R}.Finite := by
  set M : ℕ := ⌈R * entSum B⁻¹⌉₊
  refine ((box M).finite_toSet.image fun q => toR q ᵥ* B).subset ?_
  rintro v ⟨⟨q, rfl⟩, hv⟩
  refine ⟨q, ?_, rfl⟩
  simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, Finset.coe_Icc, Set.mem_Icc,
    forall_true_left]
  intro i
  have hq : toR q = (toR q ᵥ* B) ᵥ* B⁻¹ := (vecMul_vecMul_inv hB _).symm
  have hE : 0 ≤ entSum B⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : |(q i : ℝ)| ≤ M := by
    have := abs_vecMul_le (toR q ᵥ* B) B⁻¹ i
    rw [← hq] at this
    exact this.trans ((mul_le_mul_of_nonneg_right hv hE).trans (Nat.le_ceil _))
  have h2 : |q i| ≤ (M : ℤ) := by exact_mod_cast h1
  exact abs_le.1 h2

/-- The norms of the nonzero non-minimal vectors of an admissible lattice are at least `2 + η`. -/
theorem exists_gap {B : Mat} (hB : Admissible B) :
    ∃ η > 0, ∀ v ∈ lat B, v ≠ 0 → l1 v ≠ 2 → 2 + η ≤ l1 v := by
  set F := {v | v ∈ lat B ∧ l1 v ≤ 3} ∩ {v | v ≠ 0 ∧ l1 v ≠ 2}
  have hF : F.Finite := (lat_ball_finite hB.1 3).subset Set.inter_subset_left
  rcases F.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun v hv h0 h2 => ?_⟩
    by_contra hlt
    push Not at hlt
    have : v ∈ F := ⟨⟨hv, by linarith⟩, h0, h2⟩
    rw [h] at this
    exact this
  · obtain ⟨w, hw, hmin⟩ := Set.exists_min_image F l1 hF h
    have hw2 : 2 < l1 w := lt_of_le_of_ne (hB.two_le hw.1.1 hw.2.1) (Ne.symm hw.2.2)
    refine ⟨min 1 (l1 w - 2), lt_min one_pos (by linarith), fun v hv h0 h2 => ?_⟩
    by_cases h3 : l1 v ≤ 3
    · have := hmin v ⟨⟨hv, h3⟩, h0, h2⟩
      have := min_le_right 1 (l1 w - 2)
      linarith
    · have := min_le_left 1 (l1 w - 2)
      linarith

/-- The gap property of `B` with constant `ε`. -/
def GapProp (B : Mat) (ε : ℝ) : Prop :=
  ∀ B' : Mat, opNorm (B' - B) < ε →
    ∀ q : Fin 4 → ℤ, q ≠ 0 → toR q ᵥ* B ∉ minVecs B → 2 < l1 (toR q ᵥ* B')

/-- **Lemma gap.** -/
theorem gap {B : Mat} (hB : Admissible B) : ∃ ε > 0, GapProp B ε := by
  obtain ⟨η, hη, hgap⟩ := exists_gap hB
  set K := opNorm B⁻¹ + 1
  have hK : 0 < K := by have := opNorm_nonneg B⁻¹; positivity
  refine ⟨η / ((2 + η) * K), by positivity, fun B' hB' q hq hmin => ?_⟩
  set v := toR q ᵥ* B
  have hq0' : toR q ≠ 0 := fun h => hq (toR_injective (by rw [h, toR_zero]))
  have hv0 : v ≠ 0 := vecMul_ne_zero hB.1 hq0'
  have hv : 2 + η ≤ l1 v := hgap v ⟨q, rfl⟩ hv0 fun h => hmin ⟨⟨q, rfl⟩, h⟩
  have hq1 : l1 (toR q) ≤ l1 v * K := by
    have e : toR q = v ᵥ* B⁻¹ := (vecMul_vecMul_inv hB.1 _).symm
    rw [e]
    calc l1 (v ᵥ* B⁻¹) ≤ l1 v * opNorm B⁻¹ := l1_vecMul_le_opNorm _ _
      _ ≤ l1 v * K := mul_le_mul_of_nonneg_left (by linarith) (l1_nonneg _)
  have e : v = toR q ᵥ* B' + -(toR q ᵥ* (B' - B)) := by rw [vecMul_sub]; abel
  have htri : l1 v ≤ l1 (toR q ᵥ* B') + l1 (toR q ᵥ* (B' - B)) := by
    calc l1 v = l1 (toR q ᵥ* B' + -(toR q ᵥ* (B' - B))) := by rw [← e]
      _ ≤ l1 (toR q ᵥ* B') + l1 (-(toR q ᵥ* (B' - B))) := l1_add_le _ _
      _ = _ := by rw [l1_neg]
  have hd : l1 (toR q ᵥ* (B' - B)) ≤ l1 (toR q) * opNorm (B' - B) := l1_vecMul_le_opNorm _ _
  have hq0 : 0 < l1 (toR q) := lt_of_le_of_ne (l1_nonneg _) fun h => hq0' (l1_eq_zero h.symm)
  have hlt : l1 (toR q) * opNorm (B' - B) < l1 v * η / (2 + η) := by
    calc l1 (toR q) * opNorm (B' - B) < l1 (toR q) * (η / ((2 + η) * K)) :=
          mul_lt_mul_of_pos_left hB' hq0
      _ ≤ l1 v * K * (η / ((2 + η) * K)) := mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ = l1 v * η / (2 + η) := by field_simp
  have h2 : 2 ≤ l1 v - l1 v * η / (2 + η) := by
    have : l1 v - l1 v * η / (2 + η) = 2 * l1 v / (2 + η) := by field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## Deformations that keep the minimal vectors on supporting facets -/

/-- `H` lies in the common kernel `E` of the functionals `ℓ_q(H) = σ_q · (qH)`, for some choice of supporting
sign vectors `σ_q` of the minimal vectors `qB`. -/
def KeepsFacets (B H : Mat) : Prop :=
  ∀ q : Fin 4 → ℤ, toR q ᵥ* B ∈ minVecs B →
    ∃ σ : V, IsSignVec σ ∧ σ ⬝ᵥ (toR q ᵥ* B) = 2 ∧ σ ⬝ᵥ (toR q ᵥ* H) = 0

/-- Paper (2.3) and Lemma gap: if `H ∈ E`, then `ℤ⁴(B + tH)` is admissible for small `|t|`. -/
theorem admissible_add_smul {B H : Mat} (hH : KeepsFacets B H) {ε : ℝ}
    (hgap : GapProp B ε) {t : ℝ} (ht : opNorm (t • H) < ε) (hdet : (B + t • H).det ≠ 0) :
    Admissible (B + t • H) := by
  refine ⟨hdet, fun q hq => ?_⟩
  by_cases hm : toR q ᵥ* B ∈ minVecs B
  · obtain ⟨σ, hσ, h2, h0⟩ := hH q hm
    calc (2 : ℝ) = σ ⬝ᵥ (toR q ᵥ* B) + t * σ ⬝ᵥ (toR q ᵥ* H) := by rw [h2, h0]; ring
      _ = σ ⬝ᵥ (toR q ᵥ* (B + t • H)) := by
          rw [vecMul_add, vecMul_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ ≤ l1 _ := hσ.dot_le _
  · exact (hgap (B + t • H) (by rwa [add_sub_cancel_left]) q hq hm).le

/-! ## The spectral step -/

lemma prod_lt_exp (x : Fin 4 → ℝ) (hpos : ∀ i, 0 < 1 + x i) (hne : ∃ i, x i ≠ 0) :
    ∏ i, (1 + x i) < Real.exp (∑ i, x i) := by
  rw [Real.exp_sum]
  obtain ⟨j, hj⟩ := hne
  refine Finset.prod_lt_prod₀ (fun i _ => hpos i) (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · linarith [Real.add_one_le_exp (x i)]
  · linarith [Real.add_one_lt_exp hj]

lemma det_one_add_smul {T : Mat} (hH : T.IsHermitian) (t : ℝ) :
    (1 + t • T).det = ∏ i, (1 + t * hH.eigenvalues i) := by
  set U := hH.eigenvectorUnitary
  have hU : (U : Mat) * star (U : Mat) = 1 := Unitary.mul_star_self_of_mem U.2
  have hD : diagonal (fun i => 1 + t * hH.eigenvalues i) =
      1 + t • diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal, h]
  have e : 1 + t • T = (U : Mat) * diagonal (fun i => 1 + t * hH.eigenvalues i) * star (U : Mat) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU,
      Matrix.mul_smul, Matrix.smul_mul]
  have hdet : (U : Mat).det * (star (U : Mat)).det = 1 := by rw [← det_mul, hU, det_one]
  rw [e, det_mul, det_mul, det_diagonal, mul_right_comm, hdet, one_mul]

/-- For a nonzero symmetric `T`, there are arbitrarily small `t` with `0 < det(I + tT) < 1`. -/
theorem exists_det_lt_one {T : Mat} (hT : T.IsSymm) (h0 : T ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, |t| < δ ∧ 0 < (1 + t • T).det ∧ (1 + t • T).det < 1 := by
  have hH : T.IsHermitian := isHermitian_iff_isSymm.2 hT
  set μ := hH.eigenvalues
  have hne : ∃ i, μ i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (hH.eigenvalues_eq_zero_iff.1 (funext h))
  set Mx := ∑ i, |μ i| + 1
  have hMx : 0 < Mx := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (μ i); linarith
  set s := min (δ / 2) (1 / (2 * Mx))
  have hs : 0 < s := lt_min (by linarith) (by positivity)
  set t := if 0 < T.trace then -s else s
  have ht : |t| = s := by simp only [t]; split_ifs <;> simp [abs_of_pos hs]
  have htr : t * T.trace ≤ 0 := by
    simp only [t]; split_ifs with h
    · nlinarith
    · push Not at h; nlinarith
  have hsmall : ∀ i, |t * μ i| < 1 := by
    intro i
    have hi : |μ i| ≤ Mx := by
      have := Finset.single_le_sum (f := fun i => |μ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [Mx]; linarith
    rw [abs_mul, ht]
    calc s * |μ i| ≤ 1 / (2 * Mx) * Mx := mul_le_mul (min_le_right _ _) hi (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hpos : ∀ i, 0 < 1 + t * μ i := fun i => by linarith [(abs_lt.1 (hsmall i)).1]
  have htrace : T.trace = ∑ i, μ i := by simpa using hH.trace_eq_sum_eigenvalues
  have hdet := det_one_add_smul hH t
  refine ⟨t, by rw [ht]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_, ?_⟩
  · rw [hdet]; exact Finset.prod_pos fun i _ => hpos i
  · rw [hdet]
    obtain ⟨j, hj⟩ := hne
    have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
    calc ∏ i, (1 + t * μ i) < Real.exp (∑ i, t * μ i) :=
          prod_lt_exp _ hpos ⟨j, mul_ne_zero ht0 hj⟩
      _ = Real.exp (t * T.trace) := by rw [htrace, Finset.mul_sum]
      _ ≤ 1 := Real.exp_le_one_iff.2 htr

/-! ## Proposition perfection -/

/-- **Proposition perfection.** At a local minimum, `E ∩ B Sym₄ = {0}`. -/
theorem perfection {B : Mat} (hB : IsLocalMin B) {T : Mat} (hT : T.IsSymm)
    (hE : KeepsFacets B (B * T)) : T = 0 := by
  by_contra h0
  obtain ⟨ε₁, hε₁, hgap⟩ := gap hB.1
  obtain ⟨ε₂, hε₂, hloc⟩ := hB.2
  set c := opNorm (B * T) + 1
  have hc : 0 < c := by have := opNorm_nonneg (B * T); linarith
  obtain ⟨t, ht, hpos, hlt⟩ := exists_det_lt_one hT h0 (δ := min ε₁ ε₂ / c) (by positivity)
  have hsmall : opNorm (t • (B * T)) < min ε₁ ε₂ := by
    calc opNorm (t • (B * T)) ≤ |t| * opNorm (B * T) := opNorm_smul_le _ _
      _ ≤ |t| * c := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < min ε₁ ε₂ / c * c := mul_lt_mul_of_pos_right ht hc
      _ = min ε₁ ε₂ := div_mul_cancel₀ _ hc.ne'
  have hBt : B + t • (B * T) = B * (1 + t • T) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have hdet : (B + t • (B * T)).det = B.det * (1 + t • T).det := by rw [hBt, det_mul]
  have hadm := admissible_add_smul hE hgap (lt_of_lt_of_le hsmall (min_le_left _ _))
    (by rw [hdet]; exact mul_ne_zero hB.1.1 hpos.ne')
  have := hloc _ (by rw [add_sub_cancel_left]; exact lt_of_lt_of_le hsmall (min_le_right _ _)) hadm
  rw [hdet, abs_mul, abs_of_pos hpos] at this
  have hBp := abs_pos.2 hB.1.1
  nlinarith

/-- **Perfection, spanning.** The minimal vectors of a local minimum span `ℝ⁴`. -/
theorem minVecs_span {B : Mat} (hB : IsLocalMin B) : Submodule.span ℝ (minVecs B) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set u : V := fun i => f fun j => if i = j then 1 else 0
  have hfu : ∀ x, f x = u ⬝ᵥ x := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    simp [map_sum, dotProduct, u, mul_comm]
  have hu0 : u ≠ 0 := by
    intro h
    apply hf0
    exact LinearMap.ext fun x => by rw [hfu, h, zero_dotProduct]; rfl
  set T := vecMulVec u u
  have hT : T.IsSymm := transpose_vecMulVec u u
  have hT0 : T ≠ 0 := by
    intro h
    apply hu0
    funext i
    have := congrFun (congrFun h i) i
    simpa [T, vecMulVec] using this
  apply hT0
  refine perfection hB hT fun q hq => ⟨suppSign _, suppSign_isSignVec _, by rw [suppSign_dot, hq.2], ?_⟩
  have hv : u ⬝ᵥ (toR q ᵥ* B) = 0 := by
    rw [← hfu]; exact LinearMap.mem_ker.1 (hle (Submodule.subset_span hq))
  rw [← vecMul_vecMul, vecMul_vecMulVec, dotProduct_comm (toR q ᵥ* B) u, hv, zero_smul, dotProduct_zero]

/-- A lattice whose minimal vectors span `ℝ⁴` has a frame. -/
theorem exists_frame_of_span {B : Mat} (hB : B.det ≠ 0) (h : Submodule.span ℝ (minVecs B) = ⊤) :
    ∃ X, IsFrame B X := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ (minVecs B)
  have hfin : b.Finite := (minVecs_finite hB).subset hbs
  have : Finite b := hfin.to_subtype
  let bas := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, h])
  have hcard : Nat.card b = 4 := by
    rw [← Module.finrank_eq_nat_card_basis bas, Module.finrank_fin_fun]
  let e : b ≃ Fin 4 := (Finite.equivFin b).trans (finCongr hcard)
  let X : Mat := fun i => (e.symm i : V)
  have hliX : LinearIndependent ℝ X.row := hli.comp e.symm e.symm.injective
  refine ⟨X, ?_, fun i => hbs (e.symm i).2⟩
  have hu := linearIndependent_row_iff_isUnit.1 hliX
  exact ((isUnit_iff_isUnit_det X).1 hu).ne_zero

/-- A minimiser has a frame (paper §4, via Proposition perfection). -/
theorem minimiser_frame {B : Mat} (hB : Admissible B) (h : |B.det| = Dpack) : ∃ X, IsFrame B X :=
  exists_frame_of_span hB.1 (minVecs_span (isLocalMin_of_minimiser hB h))

/-! ## Rank at least ten -/

/-- A symmetric matrix with upper triangle `a`. -/
def symMat : (Fin 10 → ℝ) →ₗ[ℝ] Mat where
  toFun a := !![a 0, a 1, a 2, a 3; a 1, a 4, a 5, a 6; a 2, a 5, a 7, a 8; a 3, a 6, a 8, a 9]
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c a := by ext i j; fin_cases i <;> fin_cases j <;> simp

lemma symMat_isSymm (a : Fin 10 → ℝ) : (symMat a).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symMat]

lemma symMat_injective : Function.Injective symMat := by
  intro a b h
  funext k
  have e : ∀ i j, symMat a i j = symMat b i j := fun i j => by rw [h]
  fin_cases k
  · simpa [symMat] using e 0 0
  · simpa [symMat] using e 0 1
  · simpa [symMat] using e 0 2
  · simpa [symMat] using e 0 3
  · simpa [symMat] using e 1 1
  · simpa [symMat] using e 1 2
  · simpa [symMat] using e 1 3
  · simpa [symMat] using e 2 2
  · simpa [symMat] using e 2 3
  · simpa [symMat] using e 3 3

/-- The functional `ℓ_q(H) = σ · (qH)`. -/
def ell (σ : V) (q : Fin 4 → ℤ) : Mat →ₗ[ℝ] ℝ where
  toFun H := σ ⬝ᵥ (toR q ᵥ* H)
  map_add' H K := by rw [vecMul_add, dotProduct_add]
  map_smul' c H := by rw [vecMul_smul, dotProduct_smul]; rfl

/-- The functionals `ℓ_q`, `q ∈ S`, as one linear map `ℝ^{4×4} → ℝ^S`. -/
def ellMap (S : Finset (Fin 4 → ℤ)) (σ : (Fin 4 → ℤ) → V) : Mat →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun q : S => ell (σ q) q

/-- **Perfection, rank.** Let `S` contain one of `±q` for every minimal vector `±qB`, with supporting sign
vectors `σ_q`. Then the functionals `ℓ_q` (`q ∈ S`) have rank at least `10`, and `|S| ≥ 10`. -/
theorem perfection_rank {B : Mat} (hB : IsLocalMin B) (S : Finset (Fin 4 → ℤ))
    (hcov : ∀ q : Fin 4 → ℤ, toR q ᵥ* B ∈ minVecs B → q ∈ S ∨ -q ∈ S)
    (σ : (Fin 4 → ℤ) → V) (hσ : ∀ q ∈ S, IsSignVec (σ q) ∧ σ q ⬝ᵥ (toR q ᵥ* B) = 2) :
    10 ≤ Module.finrank ℝ (LinearMap.range (ellMap S σ)) ∧ 10 ≤ S.card := by
  set ι : (Fin 10 → ℝ) →ₗ[ℝ] Mat := (LinearMap.mulLeft ℝ B).comp symMat
  have hker : ∀ H, ellMap S σ H = 0 → KeepsFacets B H := by
    intro H hH q hq
    have hq' : ∀ r ∈ S, σ r ⬝ᵥ (toR r ᵥ* H) = 0 := fun r hr => congrFun hH ⟨r, hr⟩
    rcases hcov q hq with h | h
    · exact ⟨σ q, (hσ q h).1, (hσ q h).2, hq' q h⟩
    · refine ⟨-σ (-q), fun k => ?_, ?_, ?_⟩
      · rcases (hσ (-q) h).1 k with e | e <;> simp [e]
      · have := (hσ (-q) h).2
        rw [toR_neg, neg_vecMul, dotProduct_neg] at this
        rw [neg_dotProduct]; linarith
      · have := hq' (-q) h
        rw [toR_neg, neg_vecMul, dotProduct_neg] at this
        rw [neg_dotProduct]; linarith
  have hinj : Function.Injective ((ellMap S σ).comp ι) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hk := hker _ ha
    have := perfection hB (symMat_isSymm a) hk
    exact symMat_injective (by rw [this, map_zero])
  have h10 : Module.finrank ℝ (LinearMap.range ((ellMap S σ).comp ι)) = 10 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hle : Module.finrank ℝ (LinearMap.range ((ellMap S σ).comp ι)) ≤
      Module.finrank ℝ (LinearMap.range (ellMap S σ)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have hS : Module.finrank ℝ (LinearMap.range (ellMap S σ)) ≤ S.card := by
    calc _ ≤ Module.finrank ℝ (S → ℝ) := Submodule.finrank_le _
      _ = S.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  exact ⟨h10 ▸ hle, by omega⟩

end CrossPolytope

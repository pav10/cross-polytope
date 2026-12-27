import CrossPolytope.IndexOneCount

/-!
# Lemma E2-trace, in the case used by Proposition A-eleven (paper §5.1)

Let `ℤ⁴B` be a local minimum with `N = 10`, and use the choice `σ_q = suppSign(qB)` on the positive half.
`E = {T | ℓ_q(BT) = 0 for all q}` (`Lmap`). We show:

* `trace_sq_nonpos`: every `T ∈ E` has `tr T = 0` and `tr(T²) ≤ 0` (second-order expansion of `det(I + tT)`);
* `mem_E_of_trace`: if `tr(KT) = 0` for all `T ∈ E` and `tr(K²) = 0`, then `K ∈ E`. Indeed `dim E ≥ 6` and
  `E ∩ Sym₄ = 0` (Proposition perfection), so `K = e + s` with `e ∈ E` and `s` symmetric, and then
  `tr(s²) = tr(e²) ≤ 0` forces `s = 0`;
* `exists_K`: two elements of the half with sign vectors equal up to sign give `K = σᵀ(x − y) ∈ E` with
  `K ≠ 0`, `K² = 0`, `tr K = 0` and `det(I + tK) = 1`.
-/

open Matrix

namespace CrossPolytope.IndexOne

/-! ## A polynomial with a local minimum at `0` -/

/-- If `1 ≤ |p(t)|` near `0` whenever `p(t) ≠ 0`, for `p(t) = 1 + c₁t + c₂t² + c₃t³ + c₄t⁴`, then `c₁ = 0`
and `c₂ ≥ 0`. -/
theorem quartic {δ c1 c2 c3 c4 : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| < δ → 1 + t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4 ≠ 0 →
      1 ≤ |1 + t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4|) :
    c1 = 0 ∧ 0 ≤ c2 := by
  set C := |c1| + |c2| + |c3| + |c4| + 1
  have hC : 1 ≤ C := by
    have := abs_nonneg c1; have := abs_nonneg c2; have := abs_nonneg c3; have := abs_nonneg c4; linarith
  set δ' := min δ (1 / (2 * C))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'C : δ' * C ≤ 1 / 2 := by
    have := min_le_right δ (1 / (2 * C))
    calc δ' * C ≤ 1 / (2 * C) * C := mul_le_mul_of_nonneg_right this (by linarith)
      _ = 1 / 2 := by field_simp
  have hδ'1 : δ' ≤ 1 / 2 := by nlinarith
  -- termwise lower and upper bounds for `|t| ≤ 1`
  have hterm : ∀ t c : ℝ, ∀ k : ℕ, 1 ≤ k → |t| ≤ 1 → |t ^ k * c| ≤ |t| * |c| := by
    intro t c k hk ht
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (abs_nonneg t) ht (by omega)) (abs_nonneg c)
  have hr : ∀ t : ℝ, |t| < δ' → 0 ≤ t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4 := by
    intro t ht
    have ht1 : |t| ≤ 1 := by linarith
    have e1 := neg_abs_le (t ^ 1 * c1); have e2 := neg_abs_le (t ^ 2 * c2)
    have e3 := neg_abs_le (t ^ 3 * c3); have e4 := neg_abs_le (t ^ 4 * c4)
    have f1 := hterm t c1 1 le_rfl ht1; have f2 := hterm t c2 2 (by norm_num) ht1
    have f3 := hterm t c3 3 (by norm_num) ht1; have f4 := hterm t c4 4 (by norm_num) ht1
    rw [pow_one] at e1 f1
    have hlow : -(|t| * C) ≤ t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4 := by
      have := abs_nonneg t
      nlinarith
    have htC : |t| * C ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right ht.le (by linarith)) hδ'C
    have hpos : 0 < 1 + t * c1 + t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4 := by linarith
    have := h t (lt_of_lt_of_le ht (min_le_left _ _)) hpos.ne'
    rw [abs_of_pos hpos] at this
    linarith
  set D := |c2| + |c3| + |c4| + 1
  have hD : 1 ≤ D := by have := abs_nonneg c2; have := abs_nonneg c3; have := abs_nonneg c4; linarith
  have hup : ∀ t : ℝ, |t| ≤ 1 → t ^ 2 * c2 + t ^ 3 * c3 + t ^ 4 * c4 ≤ t ^ 2 * D := by
    intro t ht
    have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have a3 : t ^ 3 * c3 ≤ t ^ 2 * |c3| := by
      have : t ^ 3 * c3 = t ^ 2 * (t * c3) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by
        calc t * c3 ≤ |t * c3| := le_abs_self _
          _ = |t| * |c3| := abs_mul _ _
          _ ≤ 1 * |c3| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
          _ = |c3| := one_mul _) (sq_nonneg t)
    have a4 : t ^ 4 * c4 ≤ t ^ 2 * |c4| := by
      have : t ^ 4 * c4 = t ^ 2 * (t ^ 2 * c4) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      calc t ^ 2 * c4 ≤ |t ^ 2 * c4| := le_abs_self _
        _ = |t| ^ 2 * |c4| := by rw [abs_mul, abs_pow]
        _ ≤ 1 * |c4| := mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht) (abs_nonneg _)
        _ = |c4| := one_mul _
    have a2 : t ^ 2 * c2 ≤ t ^ 2 * |c2| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
    have : t ^ 2 * D = t ^ 2 * |c2| + t ^ 2 * |c3| + t ^ 2 * |c4| + t ^ 2 := by ring
    nlinarith [sq_nonneg t]
  have hc1 : c1 = 0 := by
    by_contra hne
    have hc1p : 0 < |c1| := abs_pos.2 hne
    set ε := min (δ' / 2) (|c1| / (2 * D))
    have hε : 0 < ε := lt_min (by linarith) (by positivity)
    have hε1 : ε ≤ δ' / 2 := min_le_left _ _
    have hεD : ε * D ≤ |c1| / 2 := by
      calc ε * D ≤ |c1| / (2 * D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = |c1| / 2 := by field_simp
    set t := if 0 < c1 then -ε else ε
    have ht : |t| = ε := by simp only [t]; split_ifs <;> simp [abs_of_pos hε]
    have htc : t * c1 = -(ε * |c1|) := by
      simp only [t]; split_ifs with hp
      · rw [abs_of_pos hp]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) hne)]; ring
    have h1 := hr t (by rw [ht]; linarith)
    have h2 := hup t (by rw [ht]; linarith)
    have ht2 : t ^ 2 = ε ^ 2 := by rw [← sq_abs, ht]
    have h3 : t ^ 2 * D ≤ ε * (|c1| / 2) := by
      rw [ht2]
      have := mul_le_mul_of_nonneg_left hεD hε.le
      nlinarith
    nlinarith
  refine ⟨hc1, ?_⟩
  by_contra hneg
  push Not at hneg
  set ε := min (δ' / 2) (-c2 / (2 * D))
  have hε : 0 < ε := lt_min (by linarith) (by apply div_pos <;> linarith)
  have hεD : ε * (|c3| + |c4|) ≤ -c2 / 2 := by
    have hle : ε ≤ -c2 / (2 * D) := min_le_right _ _
    have : ε * (|c3| + |c4|) ≤ ε * D := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c2]) hε.le
    calc ε * (|c3| + |c4|) ≤ ε * D := this
      _ ≤ -c2 / (2 * D) * D := mul_le_mul_of_nonneg_right hle (by linarith)
      _ = -c2 / 2 := by field_simp
  have h1 := hr ε (by rw [abs_of_pos hε]; linarith [min_le_left (δ' / 2) (-c2 / (2 * D))])
  rw [hc1] at h1
  have hε1 : ε ≤ 1 := by linarith [min_le_left (δ' / 2) (-c2 / (2 * D))]
  have b3 : ε ^ 3 * c3 ≤ ε ^ 2 * (ε * |c3|) := by
    have : ε ^ 3 * c3 = ε ^ 2 * (ε * c3) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le) (sq_nonneg ε)
  have b4 : ε ^ 4 * c4 ≤ ε ^ 2 * (ε * |c4|) := by
    have : ε ^ 4 * c4 = ε ^ 2 * (ε * (ε * c4)) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hε.le) (sq_nonneg ε)
    calc ε * c4 ≤ |ε * c4| := le_abs_self _
      _ = ε * |c4| := by rw [abs_mul, abs_of_pos hε]
      _ ≤ 1 * |c4| := mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)
      _ = |c4| := one_mul _
  have hε2 : 0 < ε ^ 2 := by positivity
  nlinarith

/-! ## The second-order expansion of `det(I + tT)` -/

/-- The cubic coefficient of `det(I + tT)`. -/
def c3 (e : Mat) : ℝ :=
  e 0 0*e 1 1*e 2 2 + e 0 0*e 1 1*e 3 3 - e 0 0*e 1 2*e 2 1 - e 0 0*e 1 3*e 3 1 + e 0 0*e 2 2*e 3 3 -
  e 0 0*e 2 3*e 3 2 - e 0 1*e 1 0*e 2 2 - e 0 1*e 1 0*e 3 3 + e 0 1*e 1 2*e 2 0 + e 0 1*e 1 3*e 3 0 +
  e 0 2*e 1 0*e 2 1 - e 0 2*e 1 1*e 2 0 - e 0 2*e 2 0*e 3 3 + e 0 2*e 2 3*e 3 0 + e 0 3*e 1 0*e 3 1 -
  e 0 3*e 1 1*e 3 0 + e 0 3*e 2 0*e 3 2 - e 0 3*e 2 2*e 3 0 + e 1 1*e 2 2*e 3 3 - e 1 1*e 2 3*e 3 2 -
  e 1 2*e 2 1*e 3 3 + e 1 2*e 2 3*e 3 1 + e 1 3*e 2 1*e 3 2 - e 1 3*e 2 2*e 3 1

theorem det_one_add_smul_expand (e : Mat) (t : ℝ) : (1 + t • e).det =
    1 + t * e.trace + t ^ 2 * ((e.trace ^ 2 - (e * e).trace) / 2) + t ^ 3 * c3 e + t ^ 4 * e.det := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero e]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.trace, Matrix.mul_apply,
    Matrix.one_apply, c3]
  ring

/-! ## The space `E` -/

/-- `T ↦ (ℓ_q(BT))_q` on the positive half. -/
noncomputable def Lmap (B : Mat) : Mat →ₗ[ℝ] (half B → ℝ) :=
  (ellMap (half B) (sgn B)).comp (LinearMap.mulLeft ℝ B)

lemma Lmap_apply (B T : Mat) : Lmap B T = ellMap (half B) (sgn B) (B * T) := rfl

lemma ell_zero {B H : Mat} (h : ellMap (half B) (sgn B) H = 0) {q : IV} (hq : q ∈ half B) :
    sgn B q ⬝ᵥ (toR q ᵥ* H) = 0 :=
  congrFun h ⟨q, hq⟩

/-- As in the proof of `perfection_rank`: the common kernel keeps every minimal vector on a facet. -/
theorem keeps_of_ell {B H : Mat} (hB : B.det ≠ 0) (h : ellMap (half B) (sgn B) H = 0) : KeepsFacets B H := by
  intro q hq
  rcases cover_half hB hq with hq' | hq'
  · exact ⟨sgn B q, (sgn_spec hB hq').1, (sgn_spec hB hq').2, ell_zero h hq'⟩
  · obtain ⟨hs, h2⟩ := sgn_spec hB hq'
    have h0 := ell_zero h hq'
    refine ⟨-sgn B (-q), fun k => ?_, ?_, ?_⟩
    · rcases hs k with e | e <;> simp [e]
    · rw [toR_neg, neg_vecMul, dotProduct_neg] at h2
      rw [neg_dotProduct]; linarith
    · rw [toR_neg, neg_vecMul, dotProduct_neg] at h0
      rw [neg_dotProduct]; linarith

/-- **Lemma E2-trace, first part.** On `E`, `tr T = 0` and `tr(T²) ≤ 0`. -/
theorem trace_sq_nonpos {B : Mat} (hB : IsLocalMin B) {e : Mat} (he : Lmap B e = 0) :
    e.trace = 0 ∧ (e * e).trace ≤ 0 := by
  have hkeep : KeepsFacets B (B * e) := keeps_of_ell hB.1.1 he
  obtain ⟨ε₁, hε₁, hgap⟩ := gap hB.1
  obtain ⟨ε₂, hε₂, hloc⟩ := hB.2
  set c := opNorm (B * e) + 1
  have hc : 0 < c := by have := opNorm_nonneg (B * e); linarith
  have hBp := abs_pos.2 hB.1.1
  obtain ⟨h1, h2⟩ := quartic (δ := min ε₁ ε₂ / c) (c3 := c3 e) (c4 := e.det) (by positivity) fun t ht hne => by
    have hsmall : opNorm (t • (B * e)) < min ε₁ ε₂ := by
      calc opNorm (t • (B * e)) ≤ |t| * opNorm (B * e) := opNorm_smul_le _ _
        _ ≤ |t| * c := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < min ε₁ ε₂ / c * c := mul_lt_mul_of_pos_right ht hc
        _ = min ε₁ ε₂ := div_mul_cancel₀ _ hc.ne'
    have hBt : B + t • (B * e) = B * (1 + t • e) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    have hdet : (B + t • (B * e)).det = B.det * (1 + t • e).det := by rw [hBt, det_mul]
    rw [← det_one_add_smul_expand] at hne ⊢
    have hadm := admissible_add_smul hkeep hgap (lt_of_lt_of_le hsmall (min_le_left _ _))
      (by rw [hdet]; exact mul_ne_zero hB.1.1 hne)
    have := hloc _ (by rw [add_sub_cancel_left]; exact lt_of_lt_of_le hsmall (min_le_right _ _)) hadm
    rw [hdet, abs_mul] at this
    nlinarith
  refine ⟨h1, ?_⟩
  rw [h1] at h2
  nlinarith

theorem finrank_mat : Module.finrank ℝ Mat = 16 := by
  rw [Module.finrank_matrix]; simp

/-- **Lemma E2-trace, the consequence used.** -/
theorem mem_E_of_trace {B : Mat} (hB : IsLocalMin B) (h10 : (half B).card = 10) {K : Mat}
    (hK : ∀ e, Lmap B e = 0 → (K * e).trace = 0) (hKK : (K * K).trace = 0) : Lmap B K = 0 := by
  have hE : 6 ≤ Module.finrank ℝ (LinearMap.ker (Lmap B)) := by
    have h := LinearMap.finrank_range_add_finrank_ker (Lmap B)
    have hr : Module.finrank ℝ (LinearMap.range (Lmap B)) ≤ 10 := by
      calc _ ≤ Module.finrank ℝ (half B → ℝ) := Submodule.finrank_le _
        _ = 10 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, h10]
    rw [finrank_mat] at h
    omega
  have hS : Module.finrank ℝ (LinearMap.range symMat) = 10 := by
    rw [LinearMap.finrank_range_of_inj symMat_injective, Module.finrank_fin_fun]
  set E := LinearMap.ker (Lmap B)
  set S := LinearMap.range symMat
  have hinf : E ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    rintro T ⟨hTE, a, rfl⟩
    have := perfection hB (symMat_isSymm a) (keeps_of_ell hB.1.1 hTE)
    rw [this]; exact Submodule.zero_mem _
  have hsup : E ⊔ S = ⊤ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq E S
    rw [hinf, finrank_bot] at h
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (E ⊔ S)
    rw [finrank_mat] at this ⊢
    omega
  have hKmem : K ∈ E ⊔ S := by rw [hsup]; trivial
  obtain ⟨e, he, s, ⟨a, rfl⟩, hes⟩ := Submodule.mem_sup.1 hKmem
  have he' : Lmap B e = 0 := he
  set s := symMat a
  have hsym : sᵀ = s := symMat_isSymm a
  have h1 := hK e he'
  have h2 := (trace_sq_nonpos hB he').2
  rw [← hes] at h1 hKK
  -- `tr(s²) = tr(e²) ≤ 0`
  have hss : (s * s).trace ≤ 0 := by
    have hc : (e * s).trace = (s * e).trace := Matrix.trace_mul_comm e s
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add] at h1 hKK
    linarith
  have hsq : (s * s).trace = ∑ i, ∑ j, s i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : s j i = s i j := by
      have := congrFun (congrFun hsym i) j
      rwa [Matrix.transpose_apply] at this
    rw [this]; ring
  have hs0 : s = 0 := by
    rw [hsq] at hss
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, s i j ^ 2 := fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have h0 := le_antisymm hss (Finset.sum_nonneg hnn)
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (s i j)).1 hi j (Finset.mem_univ _)
    simpa using hij
  rw [← hes, hs0, add_zero]
  exact he'

/-! ## The matrix `K` -/

/-- The sign vectors normalized by `σ₀ = 1`. -/
noncomputable def signClasses : Finset V :=
  Finset.univ.image fun w : Fin 3 → Fin 2 =>
    fun i : Fin 4 => if h : i = 0 then (1 : ℝ) else if w (i.pred h) = 0 then 1 else -1

lemma card_signClasses : signClasses.card ≤ 8 := by
  unfold signClasses
  exact (Finset.card_image_le).trans (by simp)

lemma mem_signClasses {τ : V} (hτ : IsSignVec τ) (h0 : τ 0 = 1) : τ ∈ signClasses := by
  refine Finset.mem_image.2 ⟨fun j => if τ j.succ = 1 then 0 else 1, Finset.mem_univ _, ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [h0]
  · have hj : (j.succ : Fin 4) ≠ 0 := Fin.succ_ne_zero j
    simp only [hj, ↓reduceDIte, Fin.pred_succ]
    rcases hτ j.succ with e | e <;> norm_num [e]

/-- The normalization `τ ↦ ±τ` with first entry `1`. -/
noncomputable def normSign (τ : V) : V := if τ 0 = 1 then τ else -τ

lemma normSign_mem {τ : V} (hτ : IsSignVec τ) : normSign τ ∈ signClasses := by
  unfold normSign
  split_ifs with h
  · exact mem_signClasses hτ h
  · refine mem_signClasses (fun k => ?_) ?_
    · rcases hτ k with e | e <;> simp [e]
    · rcases hτ 0 with e | e
      · exact absurd e h
      · simp [e]

lemma normSign_eq {τ τ' : V} (h : normSign τ = normSign τ') : τ' = τ ∨ τ' = -τ := by
  unfold normSign at h
  split_ifs at h with h1 h2 h2
  · exact Or.inl h.symm
  · right; rw [← neg_neg τ', ← h]
  · right; rw [h]
  · left; exact neg_injective h.symm

/-- **The matrix `K` of Proposition A-eleven.** A local minimum with `N = 10` has a nonzero `K ∈ E` with
`K² = 0`, `tr K = 0` and `det(I + tK) = 1`. -/
theorem exists_K {B : Mat} (hB : IsLocalMin B) (h10 : N B = 10) :
    ∃ K : Mat, K ≠ 0 ∧ K * K = 0 ∧ K.trace = 0 ∧ (∀ t : ℝ, (1 + t • K).det = 1) ∧
      KeepsFacets B (B * K) := by
  have hBd := hB.1.1
  have hcard : (half B).card = 10 := by rw [← N_eq hBd]; exact h10
  obtain ⟨qx, hqx, qy, hqy, hne, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := half B) (t := signClasses) (f := fun q => normSign (sgn B q)) (by have := card_signClasses; omega)
    fun q hq => normSign_mem (sgn_spec hBd hq).1
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = sgn B qx := ⟨_, rfl⟩
  rw [← hσdef] at hf
  obtain ⟨hσ, hσx⟩ := sgn_spec hBd hqx
  rw [← hσdef] at hσ hσx
  obtain ⟨hσy, hσy2⟩ := sgn_spec hBd hqy
  -- `qy'` is `qy` or `-qy`, with `σ · (qy' B) = 2` and `σ · (qy' H) = 0` on the kernel
  obtain ⟨qy', hy2, hyker, hy'ne⟩ : ∃ qy' : IV, σ ⬝ᵥ (toR qy' ᵥ* B) = 2 ∧
      (∀ H, ellMap (half B) (sgn B) H = 0 → σ ⬝ᵥ (toR qy' ᵥ* H) = 0) ∧ qy' ≠ qx := by
    rcases normSign_eq hf with h | h
    · refine ⟨qy, ?_, fun H hH => ?_, fun e => hne e.symm⟩
      · rw [← h]; exact hσy2
      · rw [← h]; exact ell_zero hH hqy
    · refine ⟨-qy, ?_, fun H hH => ?_, fun e => ?_⟩
      · rw [show σ = -sgn B qy by rw [h, neg_neg], toR_neg, neg_vecMul, neg_dotProduct, dotProduct_neg,
          neg_neg]
        exact hσy2
      · rw [show σ = -sgn B qy by rw [h, neg_neg], toR_neg, neg_vecMul, neg_dotProduct, dotProduct_neg,
          ell_zero hH hqy, neg_zero, neg_zero]
      · have h1 := (Finset.mem_filter.1 hqx).2
        have h2 := (Finset.mem_filter.1 hqy).2
        rw [← e] at h1
        exact (lexPos_neg (qset_ne_zero hBd (Finset.mem_filter.1 hqy).1)).1 h1 h2
  set x := toR qx ᵥ* B
  set y := toR qy' ᵥ* B
  set w := x - y
  have hxy : x ≠ y := fun e => hy'ne (toR_injective (vecMul_injective hBd e)).symm
  have hw0 : w ≠ 0 := sub_ne_zero.2 hxy
  have hwσ : w ⬝ᵥ σ = 0 := by
    rw [dotProduct_comm, dotProduct_sub, hσx, hy2, sub_self]
  set K := vecMulVec σ w
  have hσ0 : σ ≠ 0 := fun h => by
    have := hσ 0
    rw [h] at this
    norm_num at this
  have hK0 : K ≠ 0 := by
    intro h
    rcases vecMulVec_eq_zero.1 h with h | h
    · exact hσ0 h
    · exact hw0 h
  have hKK : K * K = 0 := by
    have hw' : w 0 * σ 0 + w 1 * σ 1 + w 2 * σ 2 + w 3 * σ 3 = 0 := by
      simpa [dotProduct, Fin.sum_univ_four] using hwσ
    ext i j
    simp only [K, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_four, Matrix.zero_apply]
    linear_combination (σ i * w j) * hw'
  have htr : K.trace = 0 := by
    have : K.trace = w ⬝ᵥ σ := by
      simp [K, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
    rw [this, hwσ]
  have hdet : ∀ t : ℝ, (1 + t • K).det = 1 := by
    intro t
    have : t • K = replicateCol Unit (t • σ) * replicateRow Unit w := by
      rw [← vecMulVec_eq, smul_vecMulVec]
    rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hwσ, smul_zero, add_zero]
  have hmem : Lmap B K = 0 := by
    refine mem_E_of_trace hB hcard (fun e he => ?_) (by rw [hKK, Matrix.trace_zero])
    have he' : ellMap (half B) (sgn B) (B * e) = 0 := he
    have h1 : σ ⬝ᵥ (toR qx ᵥ* (B * e)) = 0 := by rw [hσdef]; exact ell_zero he' hqx
    have h2 : σ ⬝ᵥ (toR qy' ᵥ* (B * e)) = 0 := hyker _ he'
    have : (K * e).trace = σ ⬝ᵥ (w ᵥ* e) := by
      simp only [K, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, vecMul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [this, sub_vecMul, dotProduct_sub, vecMul_vecMul, vecMul_vecMul, h1, h2, sub_zero]
  exact ⟨K, hK0, hKK, htr, hdet, keeps_of_ell hBd hmem⟩

end CrossPolytope.IndexOne

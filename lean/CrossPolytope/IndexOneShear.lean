import CrossPolytope.IndexOneTrace
import CrossPolytope.ZetaRigid

/-!
# Lemma E2-shear and Proposition A-eleven (paper §5.1)

Let `ℤ⁴B` be a selected minimiser with `N = 10` and `K` as in `exists_K`. Put `Y_t = B(I + tK)`. Then
`det Y_t = det B`, and the minimal vectors of `B` keep norm `≥ 2` along the line. Let `τ` be the supremum of
the `t ≥ 0` such that on `[0, t]` the lattice `ℤ⁴Y` is admissible and all old minimal vectors keep norm `2`.

* If at `τ` all minimal vectors were old, Lemma gap at `Y_τ` would extend this past `τ`: a lattice there whose
  old pairs were not all minimal would have `N ≤ 9`, against Proposition perfection. So `Y_τ` has a new
  minimal vector and `N(Y_τ) ≥ 11`.
* `Y_τ` is not a signed permutation of `Λ_ζ`: for `τ = 0` it is `B`, and for `τ > 0` this would contradict
  `zeta_rigid` applied to `P K P⁻¹` (here `K² = 0` gives `Y_τ (I + sK) = Y_{τ+s}`).

So `Y_τ ∈ 𝓜` has more pairs of minimal vectors than `B`, against the selection. The route differs from the
paper's set `J` but uses the same ingredients.
-/

open Matrix

namespace CrossPolytope.IndexOne

lemma l1_lip (a w : V) (s t : ℝ) : |l1 (a + s • w) - l1 (a + t • w)| ≤ |s - t| * l1 w := by
  have e1 : a + s • w = (a + t • w) + (s - t) • w := by rw [sub_smul]; abel
  have e2 : a + t • w = (a + s • w) + (t - s) • w := by rw [sub_smul]; abel
  have h1 := l1_add_le (a + t • w) ((s - t) • w)
  have h2 := l1_add_le (a + s • w) ((t - s) • w)
  rw [← e1, l1_smul] at h1
  rw [← e2, l1_smul, abs_sub_comm] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- A function with `|f t − f τ| ≤ |t − τ| L` that is `≥ c` on `[0, τ)` is `≥ c` at `τ`. -/
lemma lim_ge {f : ℝ → ℝ} {τ L c : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L) (hf : ∀ t, |f t - f τ| ≤ |t - τ| * L)
    (h : ∀ t, 0 ≤ t → t < τ → c ≤ f t) : c ≤ f τ := by
  by_contra hlt
  push Not at hlt
  set d := c - f τ
  have hdd : d = c - f τ := rfl
  have hd : 0 < d := by linarith
  set r := min τ (d / (2 * (L + 1)))
  have hr : 0 < r := lt_min hτ (by positivity)
  have h1 := h (τ - r) (by linarith [min_le_left τ (d / (2 * (L + 1)))]) (by linarith)
  have h2 := hf (τ - r)
  rw [show τ - r - τ = -r by ring, abs_neg, abs_of_pos hr] at h2
  have h3 : r * L ≤ d / 2 := by
    calc r * L ≤ d / (2 * (L + 1)) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL
      _ ≤ d / (2 * (L + 1)) * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = d / 2 := by field_simp
  have := (abs_le.1 h2).2
  linarith

lemma lim_le {f : ℝ → ℝ} {τ L c : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L) (hf : ∀ t, |f t - f τ| ≤ |t - τ| * L)
    (h : ∀ t, 0 ≤ t → t < τ → f t ≤ c) : f τ ≤ c := by
  have := lim_ge (f := fun t => -f t) (c := -c) hτ hL (fun t => by
    show |-f t - -f τ| ≤ _
    rw [show -f t - -f τ = -(f t - f τ) by ring, abs_neg]; exact hf t) (fun t h0 h1 => by
    show -c ≤ -f t
    linarith [h t h0 h1])
  change -c ≤ -f τ at this
  linarith

lemma qs_ne_zero : ∀ k : Fin 15, ZetaRigid.qs k ≠ 0 := by decide

lemma inv_l1 {P : Mat} (hP : IsSignedPerm P) (z : V) : l1 (z ᵥ* P⁻¹) = l1 z := by
  have hPd : P.det ≠ 0 := by
    intro h; have := hP.abs_det; rw [h, abs_zero] at this; norm_num at this
  rw [← hP.l1_vecMul (z ᵥ* P⁻¹), vecMul_inv_vecMul hPd]

set_option maxHeartbeats 2000000 in
/-- **Proposition A-eleven.** A selected minimiser has at least `11` pairs of minimal vectors. Here `𝓜` is
written out: admissible, `|det| = D_pack`, and not a signed permutation of `Λ_ζ`. -/
theorem eleven_le_N {B : Mat} (hB : Admissible B) (hD : |B.det| = Dpack)
    (hζ : ∀ P, IsSignedPerm P → lat B ≠ lat (Bz ζ * P))
    (hsel : ∀ B', Admissible B' → |B'.det| = Dpack → (∀ P, IsSignedPerm P → lat B' ≠ lat (Bz ζ * P)) →
      N B' ≤ N B) :
    11 ≤ N B := by
  have hloc := isLocalMin_of_minimiser hB hD
  have hBd := hB.1
  have h10 := ten_le_N hloc
  by_contra hlt
  push Not at hlt
  have hN : N B = 10 := by omega
  have hcard : (half B).card = 10 := by rw [← N_eq hBd]; exact hN
  obtain ⟨K, hK0, hKK, htr, hdet1, hkeep⟩ := exists_K hloc hN
  set Y : ℝ → Mat := fun t => B * (1 + t • K)
  have hdetY : ∀ t, (Y t).det = B.det := fun t => by simp only [Y]; rw [det_mul, hdet1, mul_one]
  have hYd : ∀ t, (Y t).det ≠ 0 := fun t => by rw [hdetY]; exact hBd
  have hvec : ∀ (q : IV) t, toR q ᵥ* Y t = toR q ᵥ* B + t • (toR q ᵥ* (B * K)) := fun q t => by
    simp only [Y]; rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, vecMul_add, vecMul_smul]
  have hY0 : Y 0 = B := by simp [Y]
  -- old minimal vectors keep norm `≥ 2`
  have hold : ∀ (q : IV) t, toR q ᵥ* B ∈ minVecs B → 2 ≤ l1 (toR q ᵥ* Y t) := fun q t hq => by
    obtain ⟨σ, hσ, h2, h0⟩ := hkeep q hq
    rw [hvec]
    calc (2 : ℝ) = σ ⬝ᵥ (toR q ᵥ* B + t • (toR q ᵥ* (B * K))) := by
          rw [dotProduct_add, dotProduct_smul, h2, h0, smul_zero, add_zero]
      _ ≤ _ := hσ.dot_le _
  have hlip : ∀ (q : IV) t t', |l1 (toR q ᵥ* Y t) - l1 (toR q ᵥ* Y t')| ≤
      |t - t'| * l1 (toR q ᵥ* (B * K)) := fun q t t' => by
    rw [hvec, hvec]; exact l1_lip _ _ t t'
  -- an old minimal vector moves
  obtain ⟨q0, hq0, hw0⟩ : ∃ q, toR q ᵥ* B ∈ minVecs B ∧ toR q ᵥ* (B * K) ≠ 0 := by
    by_contra h
    push Not at h
    apply hK0
    have hspan := minVecs_span hloc
    have hle : Submodule.span ℝ (minVecs B) ≤ LinearMap.ker (Matrix.vecMulLinear K) := by
      rw [Submodule.span_le]
      intro v hv
      obtain ⟨q, rfl⟩ := hv.1
      show toR q ᵥ* B ᵥ* K = 0
      rw [vecMul_vecMul]; exact h q hv
    rw [hspan] at hle
    ext i j
    have : Pi.single i 1 ᵥ* K = 0 := by
      simpa [Matrix.vecMulLinear] using LinearMap.mem_ker.1 (hle (Submodule.mem_top (x := (Pi.single i (1 : ℝ) : V))))
    have := congrFun this j
    simpa [vecMul, dotProduct, Pi.single_apply] using this
  have hw0pos : 0 < l1 (toR q0 ᵥ* (B * K)) :=
    lt_of_le_of_ne (l1_nonneg _) fun h => hw0 (l1_eq_zero h.symm)
  -- the good set
  set Good : ℝ → Prop := fun t =>
    Admissible (Y t) ∧ ∀ q : IV, toR q ᵥ* B ∈ minVecs B → l1 (toR q ᵥ* Y t) = 2
  set G : Set ℝ := {t | 0 ≤ t ∧ ∀ t', 0 ≤ t' → t' ≤ t → Good t'}
  have hgood0 : Good 0 := by
    refine ⟨by rw [hY0]; exact hB, fun q hq => ?_⟩
    rw [hY0]; exact hq.2
  have h0G : (0 : ℝ) ∈ G := ⟨le_rfl, fun t' h0 h1 => by rw [le_antisymm h1 h0]; exact hgood0⟩
  have hbdd : BddAbove G := by
    refine ⟨4 / l1 (toR q0 ᵥ* (B * K)), fun t ht => ?_⟩
    have h2 := (ht.2 t ht.1 le_rfl).2 q0 hq0
    rw [hvec] at h2
    have htri := l1_add_le (toR q0 ᵥ* B + t • toR q0 ᵥ* (B * K)) (-(toR q0 ᵥ* B))
    rw [add_neg_cancel_comm, l1_neg, l1_smul, abs_of_nonneg ht.1, h2, hq0.2] at htri
    rw [le_div_iff₀ hw0pos]; linarith
  set τ := sSup G
  have hτ0 : 0 ≤ τ := le_csSup hbdd h0G
  have hbelow : ∀ t, 0 ≤ t → t < τ → Good t := fun t h0 h1 => by
    obtain ⟨g, hg, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0G⟩ h1
    exact hg.2 t h0 hlt.le
  have hgoodτ : Good τ := by
    rcases eq_or_lt_of_le hτ0 with h | hpos
    · rw [← h]; exact hgood0
    refine ⟨⟨hYd τ, fun q hq => ?_⟩, fun q hq => ?_⟩
    · exact lim_ge (f := fun t => l1 (toR q ᵥ* Y t)) hpos (l1_nonneg _) (fun t => hlip q t τ) fun t h0 h1 => (hbelow t h0 h1).1.2 q hq
    · exact le_antisymm
        (lim_le (f := fun t => l1 (toR q ᵥ* Y t)) hpos (l1_nonneg _) (fun t => hlip q t τ) fun t h0 h1 => ((hbelow t h0 h1).2 q hq).le)
        (hold q τ hq)
  have hτG : τ ∈ G := ⟨hτ0, fun t' h0 hle => (lt_or_eq_of_le hle).elim (hbelow t' h0)
    fun h => h ▸ hgoodτ⟩
  -- at `τ` there is a new minimal vector
  have hnew : ∃ q : IV, toR q ᵥ* Y τ ∈ minVecs (Y τ) ∧ toR q ᵥ* B ∉ minVecs B := by
    by_contra hno
    push Not at hno
    obtain ⟨ε, hε, hgap⟩ := gap hgoodτ.1
    set c := opNorm (B * K) + 1
    have hc : 0 < c := by have := opNorm_nonneg (B * K); linarith
    set δ := ε / c
    have hδ : 0 < δ := by positivity
    have hnear : ∀ t, τ ≤ t → t < τ + δ → opNorm (Y t - Y τ) < ε := fun t h1 h2 => by
      have e : Y t - Y τ = (t - τ) • (B * K) := by
        simp only [Y]
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, sub_smul]; abel
      rw [e]
      calc opNorm ((t - τ) • (B * K)) ≤ |t - τ| * opNorm (B * K) := opNorm_smul_le _ _
        _ ≤ |t - τ| * c := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δ * c := mul_lt_mul_of_pos_right (by rw [abs_of_nonneg (by linarith)]; linarith) hc
        _ = ε := div_mul_cancel₀ _ hc.ne'
    have hadm : ∀ t, τ ≤ t → t < τ + δ → Admissible (Y t) := fun t h1 h2 => by
      refine ⟨hYd t, fun q hq => ?_⟩
      by_cases hm : toR q ᵥ* Y τ ∈ minVecs (Y τ)
      · exact hold q t (hno q hm)
      · exact (hgap _ (hnear t h1 h2) q hq hm).le
    have hgood : ∀ t, τ ≤ t → t < τ + δ → Good t := by
      intro t h1 h2
      refine ⟨hadm t h1 h2, fun q hq => ?_⟩
      by_contra hne
      have hloc' := isLocalMin_of_minimiser (hadm t h1 h2) (by rw [hdetY]; exact hD)
      have h10' := ten_le_N hloc'
      rw [N_eq (hYd t)] at h10'
      -- `q1 = ±q` lies in the half of `B`, and is no longer minimal
      obtain ⟨q1, hq1, hq1ne⟩ : ∃ q1, q1 ∈ half B ∧ l1 (toR q1 ᵥ* Y t) ≠ 2 := by
        rcases cover_half hBd hq with h | h
        · exact ⟨q, h, hne⟩
        · refine ⟨-q, h, ?_⟩
          rwa [toR_neg, neg_vecMul, l1_neg]
      have hsub : half (Y t) ⊆ (half B).erase q1 := by
        intro r hr
        have hr' := Finset.mem_filter.1 hr
        have hrm := (mem_qset (hYd t)).1 hr'.1
        have hr0 := qset_ne_zero (hYd t) hr'.1
        have hrτ : toR r ᵥ* Y τ ∈ minVecs (Y τ) := by
          by_contra hm
          have := hgap _ (hnear t h1 h2) r hr0 hm
          rw [hrm.2] at this
          exact lt_irrefl _ this
        refine Finset.mem_erase.2 ⟨fun e => hq1ne (e ▸ hrm.2), ?_⟩
        exact Finset.mem_filter.2 ⟨(mem_qset hBd).2 (hno r hrτ), hr'.2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hq1, hcard] at this
      omega
    have hmem : τ + δ / 2 ∈ G := by
      refine ⟨by linarith, fun t' h0 hle => ?_⟩
      by_cases h : t' ≤ τ
      · exact hτG.2 t' h0 h
      · exact hgood t' (le_of_lt (not_le.1 h)) (by linarith)
    have := le_csSup hbdd hmem
    linarith
  -- `N(Y_τ) ≥ 11`
  have h11 : 11 ≤ N (Y τ) := by
    obtain ⟨q, hqm, hqB⟩ := hnew
    rw [N_eq (hYd τ)]
    have hq0' : q ≠ 0 := qset_ne_zero (hYd τ) ((mem_qset (hYd τ)).2 hqm)
    obtain ⟨r, hr, hrB⟩ : ∃ r, r ∈ half (Y τ) ∧ r ∉ half B := by
      rcases cover_half (hYd τ) hqm with h | h
      · exact ⟨q, h, fun h' => hqB ((mem_qset hBd).1 (Finset.mem_filter.1 h').1)⟩
      · refine ⟨-q, h, fun h' => hqB ?_⟩
        have := (mem_qset hBd).1 (Finset.mem_filter.1 h').1
        rw [toR_neg, neg_vecMul] at this
        rw [← neg_neg (toR q ᵥ* B)]
        exact ⟨neg_mem_lat this.1, by rw [l1_neg]; exact this.2⟩
    have hsub : insert r (half B) ⊆ half (Y τ) := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hr
      · have hp' := Finset.mem_filter.1 hp
        refine Finset.mem_filter.2 ⟨(mem_qset (hYd τ)).2 ⟨⟨p, rfl⟩, ?_⟩, hp'.2⟩
        exact hgoodτ.2 p ((mem_qset hBd).1 hp'.1)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hrB, hcard] at this
    omega
  -- `Y_τ` is not a signed permutation of `Λ_ζ`
  have hYζ : ∀ P, IsSignedPerm P → lat (Y τ) ≠ lat (Bz ζ * P) := by
    intro P hP hlat
    rcases eq_or_lt_of_le hτ0 with h | hpos
    · rw [← h, hY0] at hlat; exact hζ P hP hlat
    have hPd : P.det ≠ 0 := by
      intro h; have := hP.abs_det; rw [h, abs_zero] at this; norm_num at this
    have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hPd
    obtain ⟨Wz, hW⟩ := exists_int_mul (B := Bz ζ * P) (C := Y τ) fun i => by
      rw [hlat]; exact row_mem_lat _ i
    have hWd : (Wz.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      intro h
      have := congrArg Matrix.det hW
      rw [det_mul, h, zero_mul, det_mul, det_Bζ] at this
      exact mul_ne_zero (neg_ne_zero.2 Dstar_pos.ne') hPd this.symm
    set K' := P * K * P⁻¹
    apply hK0
    have hconj : ∀ s : ℝ, 1 + s • K' = P * (1 + s • K) * P⁻¹ := fun s => by
      simp only [K', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_nonsing_inv _ hPu]
    have htr' : K'.trace = 0 := by
      simp only [K']
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPu, Matrix.one_mul, htr]
    have hdet' : ∀ s : ℝ, (1 + s • K').det = 1 := fun s => by
      rw [hconj, det_mul, det_mul, hdet1, mul_one, ← det_mul, Matrix.mul_nonsing_inv _ hPu, det_one]
    have hstep : ∀ s : ℝ, Y τ * (1 + s • K) = Y (τ + s) := fun s => by
      have hprod : (1 + τ • K) * (1 + s • K) = 1 + (τ + s) • K := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hKK, smul_zero, smul_zero, add_zero, add_smul]
        abel
      show B * (1 + τ • K) * (1 + s • K) = B * (1 + (τ + s) • K)
      rw [Matrix.mul_assoc, hprod]
    have hadm' : ∀ k : Fin 15, ∀ s : ℝ, -τ < s → s < 0 →
        2 ≤ l1 (toR (ZetaRigid.qs k) ᵥ* (Bz ζ * (1 + s • K'))) := by
      intro k s hs1 hs2
      have e : Bz ζ * (1 + s • K') = Wz.map (Int.cast : ℤ → ℝ) * Y (τ + s) * P⁻¹ := by
        rw [hconj, ← hstep, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hW, Matrix.mul_assoc _ (Y τ)]
      rw [e, ← vecMul_vecMul, inv_l1 hP, ← vecMul_vecMul, ← toR_vecMul]
      have hgs := hbelow (τ + s) (by linarith) (by linarith)
      refine hgs.1.2 _ fun h0 => qs_ne_zero k ?_
      apply toR_injective
      rw [toR_zero]
      have : toR (ZetaRigid.qs k) ᵥ* Wz.map (Int.cast : ℤ → ℝ) = 0 := by rw [← toR_vecMul, h0, toR_zero]
      by_contra hne
      exact vecMul_ne_zero hWd hne this
    have hK'0 := ZetaRigid.zeta_rigid hpos htr' hdet' hadm'
    have : K = P⁻¹ * K' * P := by
      simp only [K', ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPu, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPu, Matrix.mul_one]
    rw [this, hK'0, Matrix.mul_zero, Matrix.zero_mul]
  have := hsel (Y τ) hgoodτ.1 (by rw [hdetY]; exact hD) hYζ
  omega

/-- **Theorem indexone**, with `𝓜` written out. -/
theorem not_index_one {B X : Mat} (hB : Admissible B) (hD : |B.det| = Dpack)
    (hζ : ∀ P, IsSignedPerm P → lat B ≠ lat (Bz ζ * P))
    (hsel : ∀ B', Admissible B' → |B'.det| = Dpack → (∀ P, IsSignedPerm P → lat B' ≠ lat (Bz ζ * P)) →
      N B' ≤ N B)
    (hX : IsMaxFrame B X) : ¬ InStratum B X 0 := fun h0 => by
  have h1 := eleven_le_N hB hD hζ hsel
  have h2 := N_le_ten hB hX h0
  omega

end CrossPolytope.IndexOne

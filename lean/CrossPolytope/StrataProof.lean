import CrossPolytope.StrataAll

/-!
# Theorem strata

Every frame lattice `Γ = {c | cX ∈ ℤ⁴B}` of an admissible lattice is a signed permutation of one of the 39 lattices
`Γ_s` of Table 3. Proof:

1. `X = U B` with `U` integer, so `Γ = {c | cU ∈ ℤ⁴}`, and `1 ≤ |det U| = p ≤ 24` (Lemma frame (2)).
2. The column HNF `H` of `U` gives the same lattice, and `H` is one of the HNFs enumerated in `StrataCheck*.lean`.
3. The kernel check of `H` either rejects it (a point `w / p` of `Γ` with `0 < ‖w/p‖ < 1`, impossible by
   Lemma frame (1)) or matches it with a stratum `s` and a signed permutation `P`, which gives `Γ = Γ_s P`.
-/

open Matrix

namespace CrossPolytope

/-- The lattice `{c | c M ∈ ℤ⁴}` of an integer matrix. -/
def intLat (M : IMat) : Set V := {c | ∃ q : Fin 4 → ℤ, c ᵥ* M.map (Int.cast : ℤ → ℝ) = toR q}

lemma map_mul_cast (M N : IMat) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

lemma intLat_mono {M N : IMat} : intLat M ⊆ intLat (M * N) := by
  rintro c ⟨q, hq⟩
  exact ⟨q ᵥ* N, by rw [map_mul_cast, ← vecMul_vecMul, hq, toR_vecMul]⟩

lemma intLat_eq_of {U H N N' : IMat} (h1 : H = U * N') (h2 : U = H * N) : intLat U = intLat H := by
  apply le_antisymm
  · rw [h1]; exact intLat_mono
  · conv_rhs => rw [h2]
    exact intLat_mono

/-! ## Step 1: the frame lattice of an integer matrix -/

theorem frameLat_eq_intLat {B X : Mat} (hB : B.det ≠ 0) (hX : IsFrame B X) :
    ∃ U : IMat, X.det = U.det * B.det ∧ frameLat B X = intLat U := by
  obtain ⟨U, hU⟩ := exists_int_mul (B := X) (C := B) fun i => (hX.2 i).1
  refine ⟨U, by rw [← hU, det_mul, Int.cast_det], ?_⟩
  ext c
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, vecMul_injective hB ?_⟩
    simp only at hq ⊢
    rw [vecMul_vecMul, hU]; exact hq.symm
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only
    rw [← hq, vecMul_vecMul, hU]

/-! ## Step 3a: soundness of a rejection -/

lemma center_eq (p r : ℤ) : ∃ t : ℤ, center p r = r - p * t := by
  unfold center
  split_ifs
  · exact ⟨r / p, by rw [Int.emod_def]⟩
  · exact ⟨r / p + 1, by rw [Int.emod_def]; ring⟩

/-- A passing `rejectK` gives an integer vector `w ≠ 0` with `‖w‖ < p` and `w H ∈ pℤ⁴`. -/
lemma rejectK_sound {d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 k0 k1 k2 k3 : ℤ}
    (h : rejectK d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 k0 k1 k2 k3 = true) :
    ∃ w m : Fin 4 → ℤ, w ≠ 0 ∧ |w 0| + |w 1| + |w 2| + |w 3| < d0 * d1 * d2 * d3 ∧
      w ᵥ* mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 = (d0 * d1 * d2 * d3) • m := by
  set p := d0 * d1 * d2 * d3 with hp
  obtain ⟨t0, e0⟩ := center_eq p (k0 * (d1 * d2 * d3) + k1 * (-a10 * d2 * d3) +
    k2 * (d3 * (a10 * a21 - a20 * d1)) + k3 * (-a10 * a21 * a32 + a10 * a31 * d2 + a20 * a32 * d1 - a30 * d1 * d2))
  obtain ⟨t1, e1⟩ := center_eq p (k1 * (d0 * d2 * d3) + k2 * (-a21 * d0 * d3) + k3 * (d0 * (a21 * a32 - a31 * d2)))
  obtain ⟨t2, e2⟩ := center_eq p (k2 * (d0 * d1 * d3) + k3 * (-a32 * d0 * d1))
  obtain ⟨t3, e3⟩ := center_eq p (k3 * (d0 * d1 * d2))
  simp only [rejectK, ← hp, e0, e1, e2, e3, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h
  obtain ⟨hne, hlt⟩ := h
  set w : Fin 4 → ℤ := ![
    k0 * (d1 * d2 * d3) + k1 * (-a10 * d2 * d3) + k2 * (d3 * (a10 * a21 - a20 * d1)) +
      k3 * (-a10 * a21 * a32 + a10 * a31 * d2 + a20 * a32 * d1 - a30 * d1 * d2) - p * t0,
    k1 * (d0 * d2 * d3) + k2 * (-a21 * d0 * d3) + k3 * (d0 * (a21 * a32 - a31 * d2)) - p * t1,
    k2 * (d0 * d1 * d3) + k3 * (-a32 * d0 * d1) - p * t2,
    k3 * (d0 * d1 * d2) - p * t3]
  refine ⟨w, ![k0, k1, k2, k3] - ![t0, t1, t2, t3] ᵥ* mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3, ?_, hlt, ?_⟩
  · intro h0
    have f := fun i => congrFun h0 i
    simp only [w, Pi.zero_apply] at f
    rcases hne with ((h | h) | h) | h
    · exact h (by simpa using f 0)
    · exact h (by simpa using f 1)
    · exact h (by simpa using f 2)
    · exact h (by simpa using f 3)
  · funext j
    fin_cases j <;>
      simp [w, p, mkH, vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- A passing `rejectB` gives a point of `{c | cH ∈ ℤ⁴}` with `0 < ‖c‖ < 1`. -/
theorem rejectB_sound {d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℕ}
    (hp : 0 < d0 * d1 * d2 * d3) (h : rejectB d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 = true) :
    ∃ c ∈ intLat (mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3), c ≠ 0 ∧ l1 c < 1 := by
  simp only [rejectB, List.any_eq_true] at h
  obtain ⟨k0, -, k1, -, k2, -, k3, -, hk⟩ := h
  obtain ⟨w, m, hw0, hlt, hwm⟩ := rejectK_sound hk
  set p : ℤ := (d0 : ℤ) * d1 * d2 * d3
  have hpz : 0 < p := by simp only [p]; exact_mod_cast hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hpz
  refine ⟨((p : ℝ)⁻¹) • toR w, ⟨m, ?_⟩, ?_, ?_⟩
  · rw [smul_vecMul, ← toR_vecMul, hwm, toR_smul, smul_smul, inv_mul_cancel₀ hpr.ne', one_smul]
  · intro h0
    apply hw0
    apply toR_injective
    rw [toR_zero]
    have := congrArg (fun v => (p : ℝ) • v) h0
    simpa [smul_smul, mul_inv_cancel₀ hpr.ne'] using this
  · rw [l1_smul, abs_inv, abs_of_pos hpr, inv_mul_lt_iff₀ hpr, mul_one]
    have : l1 (toR w) = ((|w 0| + |w 1| + |w 2| + |w 3| : ℤ) : ℝ) := by
      simp [l1, toR, Fin.sum_univ_four]
    rw [this]; exact_mod_cast hlt

/-! ## Step 3b: soundness of a match -/

lemma dvdB_mat {p : ℤ} {M : IMat} (h : dvdB p M = true) : ∃ N : IMat, M = p • N := by
  refine ⟨Matrix.of fun i j => M i j / p, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, of_apply, smul_eq_mul]
  rw [mul_comm, Int.ediv_mul_cancel (dvdB_iff h i j)]

lemma scal_eq (p : ℤ) : scal p = p • (1 : IMat) := by
  ext i j; by_cases h : i = j <;> simp [scal, h]

/-- The 384 integer signed permutations are orthogonal. -/
theorem spermZ_orth : ∀ π : Fin 24, ∀ b : Fin 16,
    (spermZ π b)ᵀ * spermZ π b = 1 ∧ spermZ π b * (spermZ π b)ᵀ = 1 := by
  decide +kernel

theorem permFun_injective : ∀ π : Fin 24, Function.Injective (permFun π) := by decide

/-- `spermZ π b` is a signed permutation matrix. -/
theorem spermZ_signed (π : Fin 24) (b : Fin 16) : IsSignedPerm ((spermZ π b).map (Int.cast : ℤ → ℝ)) := by
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (permFun_injective π)),
    fun i => (sgnOf b i : ℝ), fun i => ?_, ?_⟩
  · dsimp only; unfold sgnOf; split_ifs <;> simp
  · ext i j
    simp only [spermZ, map_apply, of_apply, Equiv.ofBijective_apply]
    split_ifs <;> simp

/-- If `p ∣ A Pᵀ H_s`, `p ∣ A_s P H` and `H A = p I`, then `{c | cH ∈ ℤ⁴} = Γ_s P`. -/
theorem match_sound {H A P : IMat} {s : Fin 39} (hp : (stP s : ℤ) ≠ 0)
    (hHA : H * A = (stP s : ℤ) • 1) (hP : Pᵀ * P = 1 ∧ P * Pᵀ = 1)
    (h1 : ∃ N1 : IMat, A * Pᵀ * stH s = (stP s : ℤ) • N1)
    (h2 : ∃ N2 : IMat, stA s * P * H = (stP s : ℤ) • N2) :
    intLat H = (fun c => c ᵥ* P.map (Int.cast : ℤ → ℝ)) '' stratumLat s := by
  obtain ⟨-, -, hsA, -⟩ := strata_cert s
  set p : ℤ := (stP s : ℤ)
  obtain ⟨N1, e1⟩ := h1
  obtain ⟨N2, e2⟩ := h2
  -- `Pᵀ H_s = H N1` and `P H = H_s N2`
  have f1 : Pᵀ * stH s = H * N1 := by
    apply smul_right_injective IMat hp
    calc p • (Pᵀ * stH s) = (p • (1 : IMat)) * Pᵀ * stH s := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = H * (A * Pᵀ * stH s) := by rw [← hHA]; simp only [Matrix.mul_assoc]
      _ = p • (H * N1) := by rw [e1, Matrix.mul_smul]
  have f2 : P * H = stH s * N2 := by
    apply smul_right_injective IMat hp
    calc p • (P * H) = (p • (1 : IMat)) * P * H := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = stH s * (stA s * P * H) := by rw [← hsA]; simp only [Matrix.mul_assoc]
      _ = p • (stH s * N2) := by rw [e2, Matrix.mul_smul]
  rw [stratumLat_eq]
  ext c
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨c ᵥ* Pᵀ.map (Int.cast : ℤ → ℝ), ⟨q ᵥ* N1, ?_⟩, ?_⟩
    · rw [vecMul_vecMul, ← map_mul_cast, f1, map_mul_cast, ← vecMul_vecMul, hq, toR_vecMul]
    · simp only
      rw [vecMul_vecMul, ← map_mul_cast, hP.1]
      simp
  · rintro ⟨d, ⟨q, hq⟩, rfl⟩
    refine ⟨q ᵥ* N2, ?_⟩
    rw [vecMul_vecMul, ← map_mul_cast, f2, map_mul_cast, ← vecMul_vecMul, hq, toR_vecMul]

/-- The soundness of `checkH`: either `{c | cH ∈ ℤ⁴}` has a point with `0 < ‖c‖ < 1`, or it is some `Γ_s P`. -/
theorem checkH_sound {d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℕ} (hp : 0 < d0 * d1 * d2 * d3)
    (h : checkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 = true) :
    (∃ c ∈ intLat (mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3), c ≠ 0 ∧ l1 c < 1) ∨
      ∃ s : Fin 39, ∃ P : Mat, IsSignedPerm P ∧
        intLat (mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3) = (fun c => c ᵥ* P) '' stratumLat s := by
  simp only [checkH, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨e, -, -, he⟩
  · exact Or.inl (rejectB_sound hp h)
  · right
    simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hps, hd1⟩, hd2⟩ := he
    obtain ⟨N1, hN1⟩ := dvdB_mat hd1
    obtain ⟨N2, hN2⟩ := dvdB_mat hd2
    refine ⟨e.s, _, spermZ_signed e.perm e.bits, match_sound (P := spermZ e.perm e.bits)
      (A := adjL d0 a10 d1 a20 a21 d2 a30 a31 a32 d3) ?_ ?_
      (spermZ_orth _ _) ⟨N1, ?_⟩ ⟨N2, ?_⟩⟩
    · rw [← hps]; exact_mod_cast hp.ne'
    · rw [mul_adjL, scal_eq, hps]
    · rw [← hps, ← hN1, mul4_eq, mul4_eq]
    · rw [← hps, ← hN2, mul4_eq, mul4_eq]

/-! ## Step 2 and the theorem -/

/-- An HNF of index at most 24 is one of the matrices checked by the kernel. -/
theorem hnf_checked {H : IMat} (hH : IsHNF H) (hp : H 0 0 * H 1 1 * H 2 2 * H 3 3 ≤ 24) :
    ∃ d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℕ, 0 < d0 * d1 * d2 * d3 ∧
      H = mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 ∧ checkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 = true := by
  obtain ⟨hup, hdiag, hlow⟩ := hH
  have n : ∀ i j : Fin 4, j ≤ i → ((H i j).toNat : ℤ) = H i j := fun i j hij => by
    rcases hij.lt_or_eq with h | h
    · exact Int.toNat_of_nonneg (hlow i j h).1
    · rw [h]; exact Int.toNat_of_nonneg (hdiag i).le
  have l : ∀ i j : Fin 4, j < i → (H i j).toNat < (H i i).toNat := fun i j h => by
    have a := (hlow i j h).2; have b := (hlow i j h).1; omega
  have h0 := hdiag 0; have h1 := hdiag 1; have h2 := hdiag 2; have h3 := hdiag 3
  have q0 : 1 ≤ (H 0 0).toNat := by omega
  have q1 : 1 ≤ (H 1 1).toNat := by omega
  have q2 : 1 ≤ (H 2 2).toNat := by omega
  have q3 : 1 ≤ (H 3 3).toNat := by omega
  have hprod : (H 0 0).toNat * (H 1 1).toNat * (H 2 2).toNat * (H 3 3).toNat ≤ 24 := by
    have : (((H 0 0).toNat * (H 1 1).toNat * (H 2 2).toNat * (H 3 3).toNat : ℕ) : ℤ) ≤ 24 := by
      push_cast; rw [n 0 0 le_rfl, n 1 1 le_rfl, n 2 2 le_rfl, n 3 3 le_rfl]; exact hp
    exact_mod_cast this
  have hq := quadB_ok (mem_quadList q0 q1 q2 q3 hprod)
  simp only [quadB, List.all_eq_true, List.mem_range] at hq
  refine ⟨_, (H 1 0).toNat, _, (H 2 0).toNat, (H 2 1).toNat, _, (H 3 0).toNat, (H 3 1).toNat, (H 3 2).toNat, _,
    by positivity, ?_, hq _ (l 1 0 (by decide)) _ (l 2 0 (by decide)) _ (l 2 1 (by decide)) _ (l 3 0 (by decide))
      _ (l 3 1 (by decide)) _ (l 3 2 (by decide))⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mkH, of_apply, cons_val', empty_val', cons_val_fin_one] <;>
    first
    | exact (n _ _ (by decide)).symm
    | exact hup _ _ (by decide)

/-- **Theorem strata** [Lean]. Every frame lattice of an admissible lattice is a signed permutation of one of the
39 lattices `Γ_s` of Table 3. -/
theorem strata {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) : ∃ s, InStratum B X s := by
  obtain ⟨U, hdet, hU⟩ := frameLat_eq_intLat hB.1 hX
  have hU0 : U.det ≠ 0 := by intro h; apply hX.1; rw [hdet, h]; simp
  have h24 : |U.det| ≤ 24 := by
    have := index_le_24 hB hX
    rw [index_eq hB.1 hdet] at this
    exact_mod_cast this
  obtain ⟨H, N, N', h1, h2, hH⟩ := exists_hnf U hU0
  have hUH := intLat_eq_of h1 h2
  have hp : H 0 0 * H 1 1 * H 2 2 * H 3 3 ≤ 24 := by
    have e := abs_det_eq_of_hnf hU0 h1 h2
    rw [det_hnf hH] at e
    have : 0 < H 0 0 * H 1 1 * H 2 2 * H 3 3 := by
      have := hH.2.1; have := this 0; have := hH.2.1 1; have := hH.2.1 2; have := hH.2.1 3; positivity
    rw [abs_of_pos this] at e
    rw [e]; exact h24
  obtain ⟨d0, a10, d1, a20, a21, d2, a30, a31, a32, d3, hpos, rfl, hc⟩ := hnf_checked hH hp
  rcases checkH_sound hpos hc with ⟨c, hcm, hc0, hlt⟩ | ⟨s, P, hP, he⟩
  · rw [← hUH, ← hU] at hcm
    exact absurd (frame_one_le hB hX hcm hc0) (not_le.2 hlt)
  · exact ⟨s, P, hP, by rw [hU, hUH, he]⟩

end CrossPolytope

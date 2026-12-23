import CrossPolytope.Forced

/-!
# Proposition C-6 (paper §5.4)

`Γ₆ = {c | c₁, 2c₃, 2c₄, c₂ + c₃ + c₄ ∈ ℤ}` (0-based: `c 0`, `2 c 2`, `2 c 3`, `c 1 + c 2 + c 3 ∈ ℤ`). Lemma B-sign
makes the rows `1, 2, 3` of a frame pairwise disjoint, so two of them are axis rows `±2e_a`, `±2e_b`, and a symmetry
of `Γ₆` moves them to rows `2, 3`. For `q ∈ ℤ²` we pick `c = (q₀, q₁/2, u/2, w/2) ∈ Γ₆` with `u, w` chosen so that
`cX` has norm at most `1` on the coordinates `a, b` (`cover_parity`). Admissibility then gives
`‖(q₀, q₁/2) M‖ ≥ 1` for the 2×2 block `M` of rows `0, 1` on the other two columns, and planar Minkowski gives
`|det M| ≥ 1`, so `|det X| = 4|det M| ≥ 4` and `det Λ ≥ 1`. This replaces the projection argument of
Lemma C-axis by a direct choice of `c`.
-/

open Matrix

namespace CrossPolytope

/-! ## Changing the frame by a symmetry of `Γ` -/

theorem frame_perm {B X P : Mat} {Γ : Set V} (hX : IsFrame B X) (hP : IsSignedPerm P)
    (he : frameLat B X = (fun c => c ᵥ* P) '' Γ) : IsFrame B (P * X) ∧ frameLat B (P * X) = Γ := by
  have hP0 := hP.det_ne_zero
  refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
  · rw [det_mul]; exact mul_ne_zero hP0 hX.1
  · obtain ⟨σ, t, ht, rfl⟩ := hP
    rw [signedPerm_mul_row]
    obtain ⟨hl, hn⟩ := hX.2 (σ i)
    rcases ht i with h | h <;> rw [h]
    · simpa using hX.2 (σ i)
    · refine ⟨by simpa using neg_mem_lat hl, ?_⟩
      rw [l1_smul, hn]; norm_num
  · ext c
    change c ᵥ* (P * X) ∈ lat B ↔ c ∈ Γ
    rw [← vecMul_vecMul]
    change c ᵥ* P ∈ frameLat B X ↔ _
    rw [he]
    constructor
    · rintro ⟨d, hd, hdc⟩
      rwa [← vecMul_injective hP0 hdc]
    · intro hc; exact ⟨c, hc, rfl⟩

lemma spermZ_mul_row (π : Fin 24) (X : Mat) (i : Fin 4) :
    ((spermZ π 0).map (Int.cast : ℤ → ℝ) * X) i = X (permFun π i) := by
  funext k
  simp [spermZ, sgnOf, Matrix.mul_apply, ite_mul, Finset.sum_ite_eq]

/-- `π` is a symmetry of `Γ₆` (checked as in `match_sound`). -/
def symOK6 (π : Fin 24) : Bool :=
  dvdB (stP 6) (mul4 (mul4 (stA 6) (spermZ π 0)ᵀ) (stH 6)) && dvdB (stP 6) (mul4 (mul4 (stA 6) (spermZ π 0)) (stH 6))

/-- The transpositions `(1 2)` and `(1 3)` (0-based) are symmetries of `Γ₆`. -/
theorem symOK6_ok : symOK6 2 = true ∧ symOK6 5 = true ∧ permFun 2 = ![0, 2, 1, 3] ∧ permFun 5 = ![0, 3, 2, 1] := by
  decide +kernel

lemma stratum6_sym {π : Fin 24} (h : symOK6 π = true) :
    stratumLat 6 = (fun c => c ᵥ* (spermZ π 0).map (Int.cast : ℤ → ℝ)) '' stratumLat 6 := by
  simp only [symOK6, Bool.and_eq_true] at h
  obtain ⟨N1, hN1⟩ := dvdB_mat h.1
  obtain ⟨N2, hN2⟩ := dvdB_mat h.2
  have := match_sound (H := stH 6) (A := stA 6) (P := spermZ π 0) (s := 6) (by decide)
    (strata_cert 6).2.2.1 (spermZ_orth π 0) ⟨N1, by rw [← hN1, mul4_eq, mul4_eq]⟩
    ⟨N2, by rw [← hN2, mul4_eq, mul4_eq]⟩
  rwa [show intLat (stH 6) = stratumLat 6 from (stratumLat_eq 6).symm] at this

/-! ## A covering lemma -/

/-- Every point of `ℝ²` is within `ℓ¹`-distance `1` of an integer point `(m, n)` with `m + n ≡ e (mod 2)`. -/
lemma cover_parity (u1 u2 : ℝ) (e : ℤ) : ∃ m n : ℤ, 2 ∣ (m + n + e) ∧ |u1 - m| + |u2 - n| ≤ 1 := by
  set v1 := u1 + e
  set a := round ((v1 + u2) / 2)
  set b := round ((v1 - u2) / 2)
  have ha := abs_sub_round ((v1 + u2) / 2)
  have hb := abs_sub_round ((v1 - u2) / 2)
  refine ⟨a + b - e, a - b, ⟨a, by ring⟩, ?_⟩
  set x := (v1 + u2) - 2 * a
  set y := (v1 - u2) - 2 * b
  have hx : |x| ≤ 1 := by
    have : x = 2 * ((v1 + u2) / 2 - a) := by simp only [x]; ring
    rw [this, abs_mul]; norm_num; linarith
  have hy : |y| ≤ 1 := by
    have : y = 2 * ((v1 - u2) / 2 - b) := by simp only [y]; ring
    rw [this, abs_mul]; norm_num; linarith
  have e1 : u1 - ((a + b - e : ℤ) : ℝ) = (x + y) / 2 := by push_cast; simp only [x, y, v1]; ring
  have e2 : u2 - ((a - b : ℤ) : ℝ) = (x - y) / 2 := by push_cast; simp only [x, y, v1]; ring
  rw [e1, e2, abs_div, abs_div, abs_two]
  rw [abs_le] at hx hy
  rcases abs_cases (x + y) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases (x - y) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rw [h1, h2] <;> linarith

/-! ## The core estimate -/

lemma stH6 : stH 6 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 2, 0; 0, 1, 0, 2] := by decide

lemma mem_stratum6 (q0 q1 u w : ℤ) (h : 2 ∣ (q1 + u + w)) :
    (![(q0 : ℝ), q1 / 2, u / 2, w / 2] : V) ∈ stratumLat 6 := by
  rw [stratumLat_eq, stH6]
  obtain ⟨t, ht⟩ := h
  refine ⟨![q0, t, u, w], ?_⟩
  have ht' : ((q1 : ℝ) + u + w) = 2 * t := by exact_mod_cast ht
  funext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_four, toR] <;> linarith

lemma sum_split {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d)
    (hT : (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d}) (f : Fin 4 → ℝ) :
    ∑ k, f k = f a + f b + f c + f d := by
  rw [← Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset (Fin 4))), hT, Finset.sum_pair hcd,
    Finset.sum_pair hab]
  ring

/-- If rows `2, 3` of a frame with frame lattice `Γ₆` are axis rows, then `|det X| ≥ 4`. -/
theorem c6_core {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (he : frameLat B X = stratumLat 6)
    (h2 : (supp (X 2)).card = 1) (h3 : (supp (X 3)).card = 1) (hdis : ∀ k, X 2 k * X 3 k = 0) :
    4 ≤ |X.det| := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h3
  have z2 : ∀ k, k ≠ a → X 2 k = 0 := fun k hk => by
    by_contra h0; have := mem_supp.2 h0; rw [ha] at this; exact hk (Finset.mem_singleton.1 this)
  have z3 : ∀ k, k ≠ b → X 3 k = 0 := fun k hk => by
    by_contra h0; have := mem_supp.2 h0; rw [hb] at this; exact hk (Finset.mem_singleton.1 this)
  have n2 : X 2 a ≠ 0 := mem_supp.1 (by rw [ha]; simp)
  have n3 : X 3 b ≠ 0 := mem_supp.1 (by rw [hb]; simp)
  have hab : a ≠ b := by
    rintro rfl; exact mul_ne_zero n2 n3 (hdis a)
  have a2 : |X 2 a| = 2 := by
    have := (hX.2 2).2; unfold l1 at this
    rwa [Finset.sum_eq_single a (fun k _ hk => by rw [z2 k hk, abs_zero]) (by simp)] at this
  have a3 : |X 3 b| = 2 := by
    have := (hX.2 3).2; unfold l1 at this
    rwa [Finset.sum_eq_single b (fun k _ hk => by rw [z3 k hk, abs_zero]) (by simp)] at this
  -- the other two columns
  obtain ⟨c, d, hcd, hT⟩ := Finset.card_eq_two.1 (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]; simp :
    (Finset.univ \ {a, b} : Finset (Fin 4)).card = 2)
  have hc : c ∉ ({a, b} : Finset (Fin 4)) := by
    have : c ∈ Finset.univ \ {a, b} := by rw [hT]; simp
    exact (Finset.mem_sdiff.1 this).2
  have hd : d ∉ ({a, b} : Finset (Fin 4)) := by
    have : d ∈ Finset.univ \ {a, b} := by rw [hT]; simp
    exact (Finset.mem_sdiff.1 this).2
  have hc' := hc; have hd' := hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc' hd'
  have hsum := sum_split hab hcd hT
  -- the row operations: `Y = E X`, `det E = 1`
  set E : Mat := !![1, 0, -(X 0 a / X 2 a), -(X 0 b / X 3 b); 0, 1, -(X 1 a / X 2 a), -(X 1 b / X 3 b);
    0, 0, 1, 0; 0, 0, 0, 1]
  have hE : E.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))]
    simp [E, Fin.prod_univ_four]
  set Y := E * X
  have hY : Y.det = X.det := by rw [det_mul, hE, one_mul]
  have Yrow : ∀ i k, Y i k = ∑ j, E i j * X j k := fun i k => by simp [Y, Matrix.mul_apply]
  have Y0 : ∀ k, Y 0 k = X 0 k - X 0 a / X 2 a * X 2 k - X 0 b / X 3 b * X 3 k := fun k => by
    rw [Yrow]; simp [E, Fin.sum_univ_four]; ring
  have Y1 : ∀ k, Y 1 k = X 1 k - X 1 a / X 2 a * X 2 k - X 1 b / X 3 b * X 3 k := fun k => by
    rw [Yrow]; simp [E, Fin.sum_univ_four]; ring
  have Y2 : ∀ k, Y 2 k = X 2 k := fun k => by rw [Yrow]; simp [E, Fin.sum_univ_four]
  have Y3 : ∀ k, Y 3 k = X 3 k := fun k => by rw [Yrow]; simp [E, Fin.sum_univ_four]
  clear_value Y
  have Yoff : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ k, k ≠ c → k ≠ d → Y i k = 0 := by
    intro i hi k h1 h2
    have hk : k = a ∨ k = b := by
      by_contra hn; push Not at hn
      have : k ∈ Finset.univ \ {a, b} := by simp [hn.1, hn.2]
      rw [hT] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact h1 h
      · exact h2 h
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
    · rw [Y0, z3 _ hab, div_mul_cancel₀ _ n2]; ring
    · rw [Y0, z2 _ hab.symm, div_mul_cancel₀ _ n3]; ring
    · rw [Y1, z3 _ hab, div_mul_cancel₀ _ n2]; ring
    · rw [Y1, z2 _ hab.symm, div_mul_cancel₀ _ n3]; ring
  have Yc : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ k, k = c ∨ k = d → Y i k = X i k := by
    intro i hi k hk
    have ka : k ≠ a := by rcases hk with h | h <;> rw [h]; exacts [hc'.1, hd'.1]
    have kb : k ≠ b := by rcases hk with h | h <;> rw [h]; exacts [hc'.2, hd'.2]
    rcases hi with rfl | rfl
    · rw [Y0, z2 k ka, z3 k kb]; ring
    · rw [Y1, z2 k ka, z3 k kb]; ring
  -- the Gram determinant of `Y`
  have g22 : ∑ k, Y 2 k * Y 2 k = 4 := by
    simp_rw [Y2]; rw [Finset.sum_eq_single a (fun k _ hk => by rw [z2 k hk]; ring) (by simp)]
    nlinarith [sq_abs (X 2 a)]
  have g33 : ∑ k, Y 3 k * Y 3 k = 4 := by
    simp_rw [Y3]; rw [Finset.sum_eq_single b (fun k _ hk => by rw [z3 k hk]; ring) (by simp)]
    nlinarith [sq_abs (X 3 b)]
  have gz : ∀ i : Fin 4, ∀ j : Fin 4, i ≠ j → 2 ≤ j → ∑ k, Y i k * Y j k = 0 := by
    intro i j hij hj
    rw [hsum]
    have hj' : j = 2 ∨ j = 3 := by fin_cases j <;> simp_all
    rcases hj' with rfl | rfl
    · have : i = 0 ∨ i = 1 ∨ i = 3 := by fin_cases i <;> simp_all
      rcases this with rfl | rfl | rfl
      · simp only [Y2, z2 b hab.symm, z2 c hc'.1, z2 d hd'.1, Yoff 0 (Or.inl rfl) a (Ne.symm hc'.1) (Ne.symm hd'.1)]
        ring
      · simp only [Y2, z2 b hab.symm, z2 c hc'.1, z2 d hd'.1, Yoff 1 (Or.inr rfl) a (Ne.symm hc'.1) (Ne.symm hd'.1)]
        ring
      · simp only [Y2, Y3, z2 b hab.symm, z2 c hc'.1, z2 d hd'.1, z3 a hab]; ring
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
      rcases this with rfl | rfl | rfl
      · simp only [Y3, z3 a hab, z3 c hc'.2, z3 d hd'.2, Yoff 0 (Or.inl rfl) b (Ne.symm hc'.2) (Ne.symm hd'.2)]
        ring
      · simp only [Y3, z3 a hab, z3 c hc'.2, z3 d hd'.2, Yoff 1 (Or.inr rfl) b (Ne.symm hc'.2) (Ne.symm hd'.2)]
        ring
      · simp only [Y2, Y3, z3 a hab, z3 c hc'.2, z3 d hd'.2, z2 b hab.symm]; ring
  have hgram : Y * Yᵀ = !![∑ k, Y 0 k * Y 0 k, ∑ k, Y 0 k * Y 1 k, 0, 0;
      ∑ k, Y 0 k * Y 1 k, ∑ k, Y 1 k * Y 1 k, 0, 0; 0, 0, 4, 0; 0, 0, 0, 4] := by
    ext i j
    rw [gram_apply]
    have sym : ∀ i j : Fin 4, ∑ k, Y i k * Y j k = ∑ k, Y j k * Y i k :=
      fun i j => Finset.sum_congr rfl fun k _ => mul_comm _ _
    fin_cases i <;> fin_cases j <;> simp only [of_apply, cons_val', empty_val', cons_val_fin_one] <;>
      first
      | rfl
      | exact sym _ _
      | exact g22
      | exact g33
      | exact gz _ _ (by decide) (by decide)
      | exact (sym _ _).trans (gz _ _ (by decide) (by decide))
  have hdet := det_sq_gram Y
  rw [hgram, det_pattern, gram_two hcd (Yoff 0 (Or.inl rfl)) (Yoff 1 (Or.inr rfl)), hY,
    Yc 0 (Or.inl rfl) c (Or.inl rfl), Yc 0 (Or.inl rfl) d (Or.inr rfl), Yc 1 (Or.inr rfl) c (Or.inl rfl),
    Yc 1 (Or.inr rfl) d (Or.inr rfl)] at hdet
  set m := X 0 c * X 1 d - X 0 d * X 1 c
  -- planar Minkowski for the block `(q₀, q₁/2) M`
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![X 0 c, X 0 d; X 1 c / 2, X 1 d / 2]
  have hMdet : M.det = m / 2 := by simp [M, det_fin_two, m]; ring
  have hm0 : m ≠ 0 := by
    intro h0; apply hX.1; rw [h0] at hdet; simpa using hdet
  have hM0 : M.det ≠ 0 := by rw [hMdet]; exact div_ne_zero hm0 two_ne_zero
  have hmink := planar_minkowski hM0 (r := 1) one_pos (fun q hq => by
    -- the coordinates `a, b` of `(q₀, q₁/2, 0, 0) X`
    set u1 := (q 0 : ℝ) * X 0 a + q 1 / 2 * X 1 a
    set u2 := (q 0 : ℝ) * X 0 b + q 1 / 2 * X 1 b
    obtain ⟨m', n', hpar, hcov⟩ := cover_parity u1 u2 (q 1)
    -- `u/2 · X₂ₐ = -m'` and `w/2 · X₃ᵦ = -n'`
    obtain ⟨u, hu, hupar⟩ : ∃ u : ℤ, (u : ℝ) / 2 * X 2 a = -m' ∧ (u = m' ∨ u = -m') := by
      rcases abs_cases (X 2 a) with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨-m', by rw [h] at a2; rw [a2]; push_cast; ring, Or.inr rfl⟩
      · exact ⟨m', by have : X 2 a = -2 := by linarith
                      rw [this]; ring, Or.inl rfl⟩
    obtain ⟨w, hw, hwpar⟩ : ∃ w : ℤ, (w : ℝ) / 2 * X 3 b = -n' ∧ (w = n' ∨ w = -n') := by
      rcases abs_cases (X 3 b) with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨-n', by rw [h] at a3; rw [a3]; push_cast; ring, Or.inr rfl⟩
      · exact ⟨n', by have : X 3 b = -2 := by linarith
                      rw [this]; ring, Or.inl rfl⟩
    have h2d : 2 ∣ (q 1 + u + w) := by
      rcases hupar with rfl | rfl <;> rcases hwpar with rfl | rfl <;> omega
    set cv : V := ![(q 0 : ℝ), q 1 / 2, u / 2, w / 2]
    have hcv : cv ∈ frameLat B X := he ▸ mem_stratum6 (q 0) (q 1) u w h2d
    have hcv0 : cv ≠ 0 := by
      intro h0
      apply hq
      funext i
      fin_cases i
      · have := congrFun h0 0; simpa [cv] using this
      · have := congrFun h0 1; simp [cv] at this; simpa using this
    have hv := hB.two_le hcv (vecMul_ne_zero hX.1 hcv0)
    have hcoord : ∀ k, (cv ᵥ* X) k = q 0 * X 0 k + q 1 / 2 * X 1 k + u / 2 * X 2 k + w / 2 * X 3 k := by
      intro k; simp [cv, vecMul, dotProduct, Fin.sum_univ_four]
    unfold l1 at hv
    rw [hsum, hcoord, hcoord, hcoord, hcoord, z3 a hab, z2 b hab.symm, z2 c hc'.1, z3 c hc'.2,
      z2 d hd'.1, z3 d hd'.2] at hv
    have ea : (q 0 : ℝ) * X 0 a + q 1 / 2 * X 1 a + u / 2 * X 2 a + w / 2 * 0 = u1 - m' := by
      rw [hu]; ring
    have eb : (q 0 : ℝ) * X 0 b + q 1 / 2 * X 1 b + u / 2 * 0 + w / 2 * X 3 b = u2 - n' := by
      rw [hw]; ring
    rw [ea, eb] at hv
    have : ∑ k, |((fun i => (q i : ℝ)) ᵥ* M) k| =
        |(q 0 : ℝ) * X 0 c + q 1 / 2 * X 1 c + u / 2 * 0 + w / 2 * 0| +
          |(q 0 : ℝ) * X 0 d + q 1 / 2 * X 1 d + u / 2 * 0 + w / 2 * 0| := by
      simp [M, vecMul, dotProduct, Fin.sum_univ_two]; ring_nf
    rw [this]
    linarith)
  rw [hMdet, abs_div, abs_two] at hmink
  have h16 : 16 ≤ X.det ^ 2 := by
    rw [hdet]; nlinarith [sq_abs m, abs_nonneg m]
  nlinarith [sq_abs X.det, abs_nonneg X.det]

/-! ## Proposition C-6 -/

/-- **Proposition C-6** [Lean]: every admissible lattice with a frame in stratum `6` has determinant at least `1`. -/
theorem prop_C6 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (hst : InStratum B X 6) :
    1 ≤ |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hdetY := abs_det_frame hB.1 hY he
  have hp : (stP 6 : ℝ) = 4 := by norm_num [stP]
  rw [hp] at hdetY
  have w : ∀ i j : Fin 4, witOK 6 i j = true → ∀ k, Y i k * Y j k = 0 :=
    fun i j h k => forced_disjoint hB hY he h k
  have wit : witOK 6 1 2 = true ∧ witOK 6 1 3 = true ∧ witOK 6 2 3 = true := by decide +kernel
  have d12 := supp_disjoint (w 1 2 wit.1)
  have d13 := supp_disjoint (w 1 3 wit.2.1)
  have d23 := supp_disjoint (w 2 3 wit.2.2)
  have n1 := (supp_nonempty (hY.2 1).2).card_pos
  have n2 := (supp_nonempty (hY.2 2).2).card_pos
  have n3 := (supp_nonempty (hY.2 3).2).card_pos
  have hsum : (supp (Y 1)).card + (supp (Y 2)).card + (supp (Y 3)).card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨d13, d23⟩)]
    exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨s2, s5, p2, p5⟩ := symOK6_ok
  have key : 4 ≤ |Y.det| := by
    by_cases c2 : (supp (Y 2)).card = 1
    · by_cases c3 : (supp (Y 3)).card = 1
      · exact c6_core hB hY he c2 c3 (w 2 3 wit.2.2)
      · -- rows `1, 2` are axis rows: exchange rows `1, 3`
        have c1 : (supp (Y 1)).card = 1 := by omega
        have hP := spermZ_signed 5 0
        obtain ⟨hZ, heZ⟩ := frame_perm hY hP (he.trans (stratum6_sym s5))
        have r2 := spermZ_mul_row 5 Y 2
        have r3 := spermZ_mul_row 5 Y 3
        rw [p5] at r2 r3
        simp only [cons_val] at r2 r3
        have := c6_core hB hZ heZ (by rw [r2]; exact c2) (by rw [r3]; exact c1)
          (fun k => by rw [r2, r3, mul_comm]; exact w 1 2 wit.1 k)
        rwa [det_mul, abs_mul, (spermZ_signed 5 0).abs_det, one_mul] at this
    · -- rows `1, 3` are axis rows: exchange rows `1, 2`
      have c1 : (supp (Y 1)).card = 1 := by omega
      have c3 : (supp (Y 3)).card = 1 := by omega
      have hP := spermZ_signed 2 0
      obtain ⟨hZ, heZ⟩ := frame_perm hY hP (he.trans (stratum6_sym s2))
      have r2 := spermZ_mul_row 2 Y 2
      have r3 := spermZ_mul_row 2 Y 3
      rw [p2] at r2 r3
      simp only [cons_val] at r2 r3
      have := c6_core hB hZ heZ (by rw [r2]; exact c1) (by rw [r3]; exact c3)
        (fun k => by rw [r2, r3]; exact w 1 3 wit.2.1 k)
      rwa [det_mul, abs_mul, (spermZ_signed 2 0).abs_det, one_mul] at this
  linarith

end CrossPolytope

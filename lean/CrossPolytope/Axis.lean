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

/-- `π` is a symmetry of `Γ_s` (checked as in `match_sound`). -/
def symOK (s : Fin 39) (π : Fin 24) : Bool :=
  dvdB (stP s) (mul4 (mul4 (stA s) (spermZ π 0)ᵀ) (stH s)) && dvdB (stP s) (mul4 (mul4 (stA s) (spermZ π 0)) (stH s))

/-- The transpositions `(1 2)` and `(1 3)` (0-based) are symmetries of `Γ₆`. -/
theorem symOK6_ok : symOK 6 2 = true ∧ symOK 6 5 = true ∧ permFun 2 = ![0, 2, 1, 3] ∧ permFun 5 = ![0, 3, 2, 1] := by
  decide +kernel

lemma stratum_sym {s : Fin 39} {π : Fin 24} (h : symOK s π = true) :
    stratumLat s = (fun c => c ᵥ* (spermZ π 0).map (Int.cast : ℤ → ℝ)) '' stratumLat s := by
  simp only [symOK, Bool.and_eq_true] at h
  obtain ⟨N1, hN1⟩ := dvdB_mat h.1
  obtain ⟨N2, hN2⟩ := dvdB_mat h.2
  have hp : (stP s : ℤ) ≠ 0 := by exact_mod_cast (strata_cert s).1.ne'
  have := match_sound (H := stH s) (A := stA s) (P := spermZ π 0) (s := s) hp
    (strata_cert s).2.2.1 (spermZ_orth π 0) ⟨N1, by rw [← hN1, mul4_eq, mul4_eq]⟩
    ⟨N2, by rw [← hN2, mul4_eq, mul4_eq]⟩
  rwa [show intLat (stH s) = stratumLat s from (stratumLat_eq s).symm] at this

/-! ## Vectors of the frame lattice -/

/-- `r/p ∈ Γ_s`, checked by `r H_s ≡ 0 (mod p)`. -/
def memOK (s : Fin 39) (r : Fin 4 → ℤ) : Bool :=
  (List.finRange 4).all fun k => (r ᵥ* stH s) k % (stP s : ℤ) == 0

lemma memOK_sound {s : Fin 39} {r : Fin 4 → ℤ} (h : memOK s r = true) :
    ((stP s : ℝ)⁻¹ • toR r) ∈ stratumLat s := by
  simp only [memOK, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const] at h
  have hp : (0 : ℝ) < stP s := by exact_mod_cast (strata_cert s).1
  rw [stratumLat_eq]
  refine ⟨fun k => (r ᵥ* stH s) k / (stP s : ℤ), ?_⟩
  rw [smul_vecMul, ← toR_vecMul]
  funext k
  simp only [Pi.smul_apply, toR, smul_eq_mul]
  rw [Int.cast_div (Int.dvd_of_emod_eq_zero (h k)) (by exact_mod_cast hp.ne'), div_eq_inv_mul]
  norm_cast

lemma frameLat_add {B X : Mat} {c d : V} (hc : c ∈ frameLat B X) (hd : d ∈ frameLat B X) :
    c + d ∈ frameLat B X := by
  change (c + d) ᵥ* X ∈ lat B; rw [add_vecMul]; exact add_mem_lat hc hd

lemma frameLat_zsmul {B X : Mat} (n : ℤ) {c : V} (hc : c ∈ frameLat B X) : (n : ℝ) • c ∈ frameLat B X := by
  change ((n : ℝ) • c) ᵥ* X ∈ lat B
  obtain ⟨q, hq⟩ := hc
  refine ⟨n • q, ?_⟩
  show toR (n • q) ᵥ* B = _
  rw [toR_smul, smul_vecMul, smul_vecMul]
  exact congrArg _ hq

lemma frameLat_single {B X : Mat} (hX : IsFrame B X) (i : Fin 4) : (Pi.single i 1 : V) ∈ frameLat B X := by
  change Pi.single i 1 ᵥ* X ∈ lat B
  have : (Pi.single i 1 : V) ᵥ* X = X i := by
    funext k; simp [vecMul, dotProduct, Pi.single_apply]
  rw [this]; exact (hX.2 i).1

lemma eq_two_eps {x : ℝ} (h : |x| = 2) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ x = 2 * ε := by
  rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

lemma eps_sq {ε : ℝ} (h : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases h with rfl | rfl <;> norm_num

lemma abs_eps_mul {ε : ℝ} (h : ε = 1 ∨ ε = -1) (x : ℝ) : |ε * x| = |x| := by
  rcases h with rfl | rfl <;> simp

/-- A row with a single nonzero entry is an axis row. -/
lemma axis_row {B X : Mat} (hX : IsFrame B X) {i : Fin 4} (h : (supp (X i)).card = 1) :
    ∃ a, (∀ k, k ≠ a → X i k = 0) ∧ X i a ≠ 0 ∧ |X i a| = 2 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have z : ∀ k, k ≠ a → X i k = 0 := fun k hk => by
    by_contra h0; have := mem_supp.2 h0; rw [ha] at this; exact hk (Finset.mem_singleton.1 this)
  refine ⟨a, z, mem_supp.1 (by rw [ha]; simp), ?_⟩
  have := (hX.2 i).2; unfold l1 at this
  rwa [Finset.sum_eq_single a (fun k _ hk => by rw [z k hk, abs_zero]) (by simp)] at this

lemma compl_pair {a b : Fin 4} (hab : a ≠ b) :
    ∃ c d : Fin 4, c ≠ d ∧ (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d} :=
  Finset.card_eq_two.1 (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]; simp)

lemma compl_mem {a b c d : Fin 4} (hT : (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d}) :
    (c ≠ a ∧ c ≠ b) ∧ (d ≠ a ∧ d ≠ b) := by
  have hc : c ∈ Finset.univ \ {a, b} := by rw [hT]; simp
  have hd : d ∈ Finset.univ \ {a, b} := by rw [hT]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  exact ⟨hc.2, hd.2⟩

lemma compl_cases {a b c d k : Fin 4} (hT : (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d}) :
    k = a ∨ k = b ∨ k = c ∨ k = d := by
  by_cases h1 : k = a; · exact Or.inl h1
  by_cases h2 : k = b; · exact Or.inr (Or.inl h2)
  have : k ∈ Finset.univ \ {a, b} := by simp [h1, h2]
  rw [hT] at this; simp at this; tauto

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

/-! ## The two-axis determinant -/

lemma sum_split {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d)
    (hT : (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d}) (f : Fin 4 → ℝ) :
    ∑ k, f k = f a + f b + f c + f d := by
  rw [← Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset (Fin 4))), hT, Finset.sum_pair hcd,
    Finset.sum_pair hab]
  ring

/-- If rows `2, 3` are axis rows `±2e_a`, `±2e_b` and `{c, d}` are the other columns, then
`det X² = 16 (X₀c X₁d − X₀d X₁c)²`. -/
theorem det_axis {X : Mat} {a b c d : Fin 4} (z2 : ∀ k, k ≠ a → X 2 k = 0) (z3 : ∀ k, k ≠ b → X 3 k = 0)
    (n2 : X 2 a ≠ 0) (n3 : X 3 b ≠ 0) (a2 : |X 2 a| = 2) (a3 : |X 3 b| = 2) (hab : a ≠ b) (hcd : c ≠ d)
    (hT : (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d}) :
    X.det ^ 2 = 16 * (X 0 c * X 1 d - X 0 d * X 1 c) ^ 2 := by
  have hc' := (compl_mem hT).1
  have hd' := (compl_mem hT).2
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
  linear_combination hdet

/-! ## Lemma C-axis -/

/-- **Lemma C-axis** in coordinates: if rows `2, 3` are axis rows and the frame lattice contains `α`, `β` and
`(0, 0, 1/2, 1/2)`, then `|det(α₀₁; β₀₁)| · |det X| ≥ 2`. For `q ∈ ℤ²` the vector `q₀α + q₁β + (0, 0, m/2, n/2)`
(`m ≡ n mod 2`) lies in the frame lattice, and `(m, n)` is chosen so that it has norm `≤ 1` on the axis columns. -/
theorem axis_core {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) {α β : V} (hα : α ∈ frameLat B X)
    (hβ : β ∈ frameLat B X) (hh : (![0, 0, 1 / 2, 1 / 2] : V) ∈ frameLat B X) (hP : α 0 * β 1 - α 1 * β 0 ≠ 0)
    (h2 : (supp (X 2)).card = 1) (h3 : (supp (X 3)).card = 1) (hdis : ∀ k, X 2 k * X 3 k = 0) :
    2 ≤ |α 0 * β 1 - α 1 * β 0| * |X.det| := by
  obtain ⟨a, z2, n2, a2⟩ := axis_row hX h2
  obtain ⟨b, z3, n3, a3⟩ := axis_row hX h3
  have hab : a ≠ b := by rintro rfl; exact mul_ne_zero n2 n3 (hdis a)
  obtain ⟨c, d, hcd, hT⟩ := compl_pair hab
  obtain ⟨hc', hd'⟩ := compl_mem hT
  have hsum := sum_split hab hcd hT
  have hdet := det_axis z2 z3 n2 n3 a2 a3 hab hcd hT
  set m := X 0 c * X 1 d - X 0 d * X 1 c
  set dP := α 0 * β 1 - α 1 * β 0
  set N : Matrix (Fin 2) (Fin 2) ℝ := !![α 0, α 1; β 0, β 1] * !![X 0 c, X 0 d; X 1 c, X 1 d]
  have hNdet : N.det = dP * m := by simp [N, det_fin_two, dP, m]; ring
  have hm0 : m ≠ 0 := by intro h0; apply hX.1; rw [h0] at hdet; simpa using hdet
  have hN0 : N.det ≠ 0 := by rw [hNdet]; exact mul_ne_zero hP hm0
  obtain ⟨εa, hεa, hXa⟩ := eq_two_eps a2
  obtain ⟨εb, hεb, hXb⟩ := eq_two_eps a3
  have hmink := planar_minkowski hN0 (r := 1) one_pos (fun q hq => by
    set base : V := (q 0 : ℝ) • α + (q 1 : ℝ) • β
    have hbase : base ∈ frameLat B X := frameLat_add (frameLat_zsmul _ hα) (frameLat_zsmul _ hβ)
    set u1 := (base ᵥ* X) a
    set u2 := (base ᵥ* X) b
    obtain ⟨m', n', hpar, hcov⟩ := cover_parity (-(εa * u1)) (-(εb * u2)) 0
    obtain ⟨t, ht⟩ := hpar
    set v : V := ![0, 0, (m' : ℝ) / 2, (n' : ℝ) / 2]
    have hv : v ∈ frameLat B X := by
      have : v = ((t - n' : ℤ) : ℝ) • (Pi.single 2 1 : V) + (n' : ℝ) • ![0, 0, 1 / 2, 1 / 2] := by
        have ht' : (m' : ℝ) = 2 * t - n' := by have : ((m' + n' + 0 : ℤ) : ℝ) = 2 * t := by exact_mod_cast ht
                                               push_cast at this; linarith
        funext i; fin_cases i <;> simp [v, ht'] <;> ring
      rw [this]; exact frameLat_add (frameLat_zsmul _ (frameLat_single hX 2)) (frameLat_zsmul _ hh)
    have hcv := frameLat_add hbase hv
    have hcv0 : base + v ≠ 0 := by
      intro h0
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp [base, v] at e0 e1
      have q0 : (q 0 : ℝ) * dP = 0 := by simp only [dP]; linear_combination β 1 * e0 - β 0 * e1
      have q1 : (q 1 : ℝ) * dP = 0 := by simp only [dP]; linear_combination α 0 * e1 - α 1 * e0
      apply hq
      funext i
      fin_cases i
      · exact_mod_cast (mul_eq_zero.1 q0).resolve_right hP
      · exact_mod_cast (mul_eq_zero.1 q1).resolve_right hP
    have hv2 := hB.two_le hcv (vecMul_ne_zero hX.1 hcv0)
    have hcoord : ∀ k, ((base + v) ᵥ* X) k = (base ᵥ* X) k + m' / 2 * X 2 k + n' / 2 * X 3 k := by
      intro k; rw [add_vecMul]; simp [v, vecMul, dotProduct, Fin.sum_univ_four]; ring
    have hbc : ∀ k, k = c ∨ k = d → (base ᵥ* X) k = (q 0 * α 0 + q 1 * β 0) * X 0 k + (q 0 * α 1 + q 1 * β 1) * X 1 k := by
      intro k hk
      have ka : k ≠ a := by rcases hk with h | h <;> rw [h]; exacts [hc'.1, hd'.1]
      have kb : k ≠ b := by rcases hk with h | h <;> rw [h]; exacts [hc'.2, hd'.2]
      simp [base, vecMul, dotProduct, Fin.sum_univ_four, z2 k ka, z3 k kb]
      try ring
    unfold l1 at hv2
    rw [hsum, hcoord, hcoord, hcoord, hcoord, z3 a hab, z2 b hab.symm, z2 c hc'.1, z3 c hc'.2,
      z2 d hd'.1, z3 d hd'.2, hbc c (Or.inl rfl), hbc d (Or.inr rfl), hXa, hXb] at hv2
    have ea : |u1 + m' / 2 * (2 * εa) + n' / 2 * 0| = |-(εa * u1) - m'| := by
      rw [show u1 + m' / 2 * (2 * εa) + n' / 2 * 0 = -εa * (-(εa * u1) - m') by
        linear_combination (-u1) * eps_sq hεa, abs_mul, abs_neg]
      rcases hεa with h | h <;> simp [h]
    have eb : |u2 + m' / 2 * 0 + n' / 2 * (2 * εb)| = |-(εb * u2) - n'| := by
      rw [show u2 + m' / 2 * 0 + n' / 2 * (2 * εb) = -εb * (-(εb * u2) - n') by
        linear_combination (-u2) * eps_sq hεb, abs_mul, abs_neg]
      rcases hεb with h | h <;> simp [h]
    rw [ea, eb] at hv2
    have : ∑ k, |((fun i => (q i : ℝ)) ᵥ* N) k| =
        |(q 0 * α 0 + q 1 * β 0) * X 0 c + (q 0 * α 1 + q 1 * β 1) * X 1 c + m' / 2 * 0 + n' / 2 * 0| +
          |(q 0 * α 0 + q 1 * β 0) * X 0 d + (q 0 * α 1 + q 1 * β 1) * X 1 d + m' / 2 * 0 + n' / 2 * 0| := by
      simp [N, vecMul, dotProduct, Fin.sum_univ_two]; ring_nf
    rw [this]
    linarith)
  rw [hNdet, abs_mul] at hmink
  have hXm : |X.det| = 4 * |m| := by
    have : |X.det| ^ 2 = (4 * |m|) ^ 2 := by rw [sq_abs, hdet, mul_pow, sq_abs]; ring
    exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1 this
  rw [hXm]; nlinarith [abs_nonneg dP, abs_nonneg m]

/-! ## Proposition C-6 -/

lemma vec_eq (p : ℝ) (r : Fin 4 → ℤ) (v : V) (h : ∀ i, (r i : ℝ) = p * v i) (hp : p ≠ 0) : p⁻¹ • toR r = v := by
  funext i; simp [toR, h i, hp]

theorem memOK6 : memOK 6 ![4, 0, 0, 0] = true ∧ memOK 6 ![0, 2, 2, 0] = true ∧ memOK 6 ![0, 0, 2, 2] = true ∧
    stP 6 = 4 := by decide +kernel

/-- If rows `2, 3` of a frame with frame lattice `Γ₆` are axis rows, then `|det X| ≥ 4`. -/
theorem c6_core {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (he : frameLat B X = stratumLat 6)
    (h2 : (supp (X 2)).card = 1) (h3 : (supp (X 3)).card = 1) (hdis : ∀ k, X 2 k * X 3 k = 0) :
    4 ≤ |X.det| := by
  obtain ⟨m1, m2, m3, hp⟩ := memOK6
  have mem : ∀ {r : Fin 4 → ℤ} {v : V}, memOK 6 r = true → (∀ i, (r i : ℝ) = 4 * v i) → v ∈ frameLat B X :=
    fun hr hv => by
      have := memOK_sound hr
      rw [hp, show ((4 : ℕ) : ℝ) = 4 by norm_num, vec_eq 4 _ _ hv (by norm_num)] at this
      exact he ▸ this
  have := axis_core hB hX (α := ![1, 0, 0, 0]) (β := ![0, 1 / 2, 1 / 2, 0])
    (mem m1 fun i => by fin_cases i <;> norm_num) (mem m2 fun i => by fin_cases i <;> norm_num)
    (mem m3 fun i => by fin_cases i <;> norm_num) (by norm_num) h2 h3 hdis
  norm_num at this
  linarith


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
        obtain ⟨hZ, heZ⟩ := frame_perm hY hP (he.trans (stratum_sym s5))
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
      obtain ⟨hZ, heZ⟩ := frame_perm hY hP (he.trans (stratum_sym s2))
      have r2 := spermZ_mul_row 2 Y 2
      have r3 := spermZ_mul_row 2 Y 3
      rw [p2] at r2 r3
      simp only [cons_val] at r2 r3
      have := c6_core hB hZ heZ (by rw [r2]; exact c1) (by rw [r3]; exact c3)
        (fun k => by rw [r2, r3]; exact w 1 3 wit.2.1 k)
      rwa [det_mul, abs_mul, (spermZ_signed 2 0).abs_det, one_mul] at this
  linarith

end CrossPolytope

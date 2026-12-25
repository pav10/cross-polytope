import CrossPolytope.D2S14

/-!
# Stratum 14: the hand reduction (paper v1n §5.6, Lemma D2-14hand and the proof of Proposition D2-masses)

`Valid Y σ τ` says `σ·(5u) ≥ 10` and `τ·(5w) ≥ 10`; `H = {j : σ_j = τ_j}`. The steps:
* `|H| ∈ {0, 4}` is impossible (`not_extreme`);
* `|H| ∈ {1, 3}` reduces to `𝓔₁` (`odd_close`: the third map, normalisation, Lemma D2-14hand (2), the search);
* `|H| = 2` with `σ, τ` the sign vectors of `u, w`: a vanishing coordinate changes `|H|` by one; otherwise `u > 0`,
  `H = {1, 2}`, a positive diagonal and an orbit word reach `𝓔₂` (`even_close`).
-/

open Matrix MassBox MassData

namespace CrossPolytope

/-! ## Sign vectors and moves -/

def s0 : Fin 4 → Bool := fun _ => false
def t14 : Fin 4 → Bool := ![false, true, true, true]
def t12 : Fin 4 → Bool := ![false, false, true, true]

lemma cutF_cv (c : List ℤ) (m : ℕ) (X : Mat) : cutF c m X = cv (toV c) (sgv fun j => m.testBit j) X := by
  unfold cutF cv sgv sg toV
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold sgn; split_ifs <;> simp

theorem mask_facts : (fun j : Fin 4 => Nat.testBit 0 j) = s0 ∧ (fun j : Fin 4 => Nat.testBit 14 j) = t14 ∧
    (fun j : Fin 4 => Nat.testBit 12 j) = t12 ∧ toV [1, 1, 2, 2] = cu ∧ toV [2, 2, -1, -1] = cw := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext j; fin_cases j <;> rfl)

lemma valid_col {Y : Mat} {σ τ : Fin 4 → Bool} (h : Valid Y σ τ) (p : Equiv.Perm (Fin 4)) (eb : Fin 4 → Bool) :
    Valid (colMove p (fun k => (sg (eb k) : ℝ)) Y) (fun k => xor (σ (p k)) (eb k)) (fun k => xor (τ (p k)) (eb k)) := by
  unfold Valid at *
  rw [cv_col, cv_col]
  simp only [Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  exact h

lemma valid_row {Y : Mat} {σ τ : Fin 4 → Bool} (h : Valid Y σ τ) {π : Equiv.Perm (Fin 4)} {γ : Fin 4 → ℤ}
    (h1 : rowTest π γ cu = cu) (h2 : rowTest π γ cw = cw) : Valid (rowMove π γ Y) σ τ := by
  unfold Valid at *; rw [cv_row, cv_row, h1, h2]; exact h

lemma valid_rowB {Y : Mat} {σ τ : Fin 4 → Bool} (h : Valid Y σ τ) {π : Equiv.Perm (Fin 4)} {γ : Fin 4 → ℤ}
    (h1 : rowTest π γ cu = -cw) (h2 : rowTest π γ cw = cu) : Valid (rowMove π γ Y) (fun k => !τ k) σ := by
  unfold Valid at *; rw [cv_row, cv_row, h1, h2, cv_neg, sgv_not, neg_neg]; exact ⟨h.2, h.1⟩

lemma valid_B {Y : Mat} {σ τ : Fin 4 → Bool} (h : Valid Y σ τ) : Valid (rowMove piB gB Y) (fun k => !τ k) σ :=
  valid_rowB h rowTest_facts.2.2.2.2.1 rowTest_facts.2.2.2.2.2

lemma valid_sw01 {Y : Mat} {σ τ : Fin 4 → Bool} (h : Valid Y σ τ) : Valid (rowMove (Equiv.swap 0 1) one4 Y) σ τ :=
  valid_row h rowTest_facts.1 rowTest_facts.2.1

lemma valid_sw23 {Y : Mat} {σ τ : Fin 4 → Bool} (h : Valid Y σ τ) : Valid (rowMove (Equiv.swap 2 3) one4 Y) σ τ :=
  valid_row h rowTest_facts.2.2.1 rowTest_facts.2.2.2.1

lemma good_col {Y : Mat} (h : Good14 Y) (p : Equiv.Perm (Fin 4)) (eb : Fin 4 → Bool) :
    Good14 (colMove p (fun k => (sg (eb k) : ℝ)) Y) := colMove_good h p fun k => abs_sg _

lemma det_col (Y : Mat) (p : Equiv.Perm (Fin 4)) (eb : Fin 4 → Bool) :
    |(colMove p (fun k => (sg (eb k) : ℝ)) Y).det| = |Y.det| := colMove_det p (fun k => abs_sg _) Y

lemma one4_abs : ∀ r, |((one4 r : ℤ) : ℝ)| = 1 := fun r => by simp [one4]
lemma gB_abs : ∀ r, |((gB r : ℤ) : ℝ)| = 1 := fun r => by fin_cases r <;> simp [gB]

/-- The count of `H`. -/
def cntH (σ τ : Fin 4 → Bool) : ℕ := cnt fun j => σ j == τ j

theorem cnt_B : ∀ σ τ : Fin 4 → Bool, cntH (fun k => !τ k) σ = 4 - cntH σ τ := by decide
theorem cnt_norm : ∀ σ τ : Fin 4 → Bool, cntH s0 (fun k => xor (τ k) (σ k)) = cntH σ τ := by decide
theorem cnt_four : ∀ σ τ : Fin 4 → Bool, cntH σ τ = 4 → τ = σ := by decide
theorem cnt_zero : ∀ σ τ : Fin 4 → Bool, cntH σ τ = 0 → τ = fun k => !σ k := by decide
theorem cnt_flipσ : ∀ σ τ : Fin 4 → Bool, ∀ k, cntH σ τ = 2 → cntH (Function.update σ k (!σ k)) τ = 1 ∨
    cntH (Function.update σ k (!σ k)) τ = 3 := by decide
theorem cnt_flipτ : ∀ σ τ : Fin 4 → Bool, ∀ k, cntH σ τ = 2 → cntH σ (Function.update τ k (!τ k)) = 1 ∨
    cntH σ (Function.update τ k (!τ k)) = 3 := by decide
theorem cnt_le : ∀ σ τ : Fin 4 → Bool, cntH σ τ ≤ 4 := by decide

theorem perm_one : ∀ t : Fin 4 → Bool, cntH s0 t = 1 → ∃ π : Equiv.Perm (Fin 4),
    (fun k => xor (t (π k)) false) = t14 := by decide
theorem perm_two : ∀ t : Fin 4 → Bool, cntH s0 t = 2 → ∃ π : Equiv.Perm (Fin 4),
    (fun k => xor (t (π k)) false) = t12 := by decide
theorem perm_ab : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b → ∃ π : Equiv.Perm (Fin 4), π 0 = 0 ∧ π 1 = a ∧ π 2 = b ∧
    (fun k => xor (t14 (π k)) false) = t14 := by decide
theorem perm_s0 : ∀ p : Equiv.Perm (Fin 4), (fun k => xor (s0 (p k)) false) = s0 := by decide
theorem perm_t12 : (fun k => xor (t12 (Equiv.swap (0 : Fin 4) 1 k)) false) = t12 ∧
    (fun k => xor (t12 (Equiv.swap (2 : Fin 4) 3 k)) false) = t12 := by decide

lemma xor_self_fun (σ : Fin 4 → Bool) : (fun k => xor (σ ((1 : Equiv.Perm (Fin 4)) k)) (σ k)) = s0 := by
  funext k; simp [s0]

/-! ## Linear bounds -/

lemma pn (x : ℝ) : 0 ≤ max x 0 ∧ 0 ≤ max (-x) 0 ∧ x = max x 0 - max (-x) 0 ∧ |x| = max x 0 + max (-x) 0 ∧
    (x ≤ 0 → max x 0 = 0) ∧ (0 ≤ x → max (-x) 0 = 0) := by
  rcases le_total 0 x with h | h
  · simp [h, abs_of_nonneg h]; intro; linarith
  · simp [h, abs_of_nonpos h]; intro; linarith

/-- `cv` is at most `2 ‖c‖`. -/
lemma cv_le (c : Fin 4 → ℤ) (s : Fin 4 → Bool) {Y : Mat} (hY : ∀ r, ∑ k, |Y r k| = 2) :
    cv c (sgv s) Y ≤ 2 * ∑ r, |(c r : ℝ)| := by
  unfold cv
  calc ∑ k, ((sgv s k : ℤ) : ℝ) * ∑ r, (c r : ℝ) * Y r k ≤ ∑ k, ∑ r, |(c r : ℝ)| * |Y r k| := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, show |((sgv s k : ℤ) : ℝ)| = 1 from abs_sg _, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun r _ => abs_mul _ _
    _ = 2 * ∑ r, |(c r : ℝ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, hY r]; ring

lemma cv_add (c c' : Fin 4 → ℤ) (s : Fin 4 → ℤ) (Y : Mat) (a : ℤ) :
    cv c s Y + a * cv c' s Y = cv (c + a • c') s Y := by
  unfold cv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_; ring

/-- `|H| ∈ {0, 4}` is impossible. -/
theorem not_extreme {Y : Mat} {σ τ : Fin 4 → Bool} (hG : Good14 Y) (h : Valid Y σ τ)
    (hc : cntH σ τ = 0 ∨ cntH σ τ = 4) : False := by
  obtain ⟨h1, h2⟩ := h
  rcases hc with hc | hc
  · rw [cnt_zero σ τ hc, sgv_not, ← cv_neg] at h2
    have := cv_add cu (-cw) (sgv σ) Y 2
    have e : cu + (2 : ℤ) • -cw = ![-3, -3, 4, 4] := by funext r; fin_cases r <;> rfl
    rw [e] at this
    have hb := cv_le ![-3, -3, 4, 4] σ hG.1
    simp [Fin.sum_univ_four] at hb
    norm_num at hb this
    linarith
  · rw [cnt_four σ τ hc] at h2
    have := cv_add cu cw (sgv σ) Y 2
    have e : cu + (2 : ℤ) • cw = ![5, 5, 0, 0] := by funext r; fin_cases r <;> rfl
    rw [e] at this
    have hb := cv_le ![5, 5, 0, 0] σ hG.1
    simp [Fin.sum_univ_four] at hb
    norm_num at hb this
    linarith

/-! ## Expanded forms -/

lemma norms_of {X : Mat} (hG : Good14 X) : ∀ r : Fin 4, |X r 0| + |X r 1| + |X r 2| + |X r 3| = 2 := fun r => by
  have := hG.1 r; simpa [Fin.sum_univ_four] using this

lemma valid_s0_t14 {X : Mat} (h : Valid X s0 t14) :
    10 ≤ (X 0 0 + X 1 0 + 2 * X 2 0 + 2 * X 3 0) + (X 0 1 + X 1 1 + 2 * X 2 1 + 2 * X 3 1) +
      (X 0 2 + X 1 2 + 2 * X 2 2 + 2 * X 3 2) + (X 0 3 + X 1 3 + 2 * X 2 3 + 2 * X 3 3) ∧
    10 ≤ (2 * X 0 0 + 2 * X 1 0 - X 2 0 - X 3 0) - (2 * X 0 1 + 2 * X 1 1 - X 2 1 - X 3 1) -
      (2 * X 0 2 + 2 * X 1 2 - X 2 2 - X 3 2) - (2 * X 0 3 + 2 * X 1 3 - X 2 3 - X 3 3) := by
  obtain ⟨h1, h2⟩ := h
  simp only [cv, sgv, sg, s0, t14, cu, cw, Fin.sum_univ_four] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

lemma valid_s0_t12 {X : Mat} (h : Valid X s0 t12) :
    10 ≤ (X 0 0 + X 1 0 + 2 * X 2 0 + 2 * X 3 0) + (X 0 1 + X 1 1 + 2 * X 2 1 + 2 * X 3 1) +
      (X 0 2 + X 1 2 + 2 * X 2 2 + 2 * X 3 2) + (X 0 3 + X 1 3 + 2 * X 2 3 + 2 * X 3 3) ∧
    10 ≤ (2 * X 0 0 + 2 * X 1 0 - X 2 0 - X 3 0) + (2 * X 0 1 + 2 * X 1 1 - X 2 1 - X 3 1) -
      (2 * X 0 2 + 2 * X 1 2 - X 2 2 - X 3 2) - (2 * X 0 3 + 2 * X 1 3 - X 2 3 - X 3 3) := by
  obtain ⟨h1, h2⟩ := h
  simp only [cv, sgv, sg, s0, t12, cu, cw, Fin.sum_univ_four] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

lemma ab_a (a b c d : ℝ) : |2 * a - 3 * b - c - d| ≤ 2 * |a| + 3 * |b| + |c| + |d| := by
  rw [abs_le]; constructor <;>
    linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, le_abs_self c, neg_abs_le c,
      le_abs_self d, neg_abs_le d]

lemma ab_b (a b c d : ℝ) : |2 * a - 3 * b - c - d| ≤ |2 * a - 3 * b| + |c| + |d| := by
  rw [abs_le]; constructor <;>
    linarith [le_abs_self (2 * a - 3 * b), neg_abs_le (2 * a - 3 * b), le_abs_self c, neg_abs_le c,
      le_abs_self d, neg_abs_le d]

/-! ## Lemma D2-14hand -/

/-- **Lemma D2-14hand (2)**, after normalisation: `σ = 1`, `H = {1}`, `X₁₁ ≥ X₂₁`. -/
theorem hand2 {X : Mat} (hG : Good14 X) (h : Valid X s0 t14) (hab : X 1 0 ≤ X 0 0) :
    11 / 6 ≤ X 0 0 ∧ 1 / 2 ≤ X 1 0 ∧ X 1 0 ≤ 2 / 3 ∧ (X 1 1 < 0 ∨ X 1 2 < 0 ∨ X 1 3 < 0) ∧
      (0 < X 1 1 ∨ 0 < X 1 2 ∨ 0 < X 1 3) := by
  obtain ⟨hs, ht⟩ := valid_s0_t14 h
  have N := norms_of hG
  have N0 := N 0; have N1 := N 1; have N2 := N 2; have N3 := N 3
  obtain ⟨p00, n00, e00, a00, z00, w00⟩ := pn (X 0 0)
  obtain ⟨p01, n01, e01, a01, z01, w01⟩ := pn (X 0 1)
  obtain ⟨p02, n02, e02, a02, z02, w02⟩ := pn (X 0 2)
  obtain ⟨p03, n03, e03, a03, z03, w03⟩ := pn (X 0 3)
  obtain ⟨p10, n10, e10, a10, z10, w10⟩ := pn (X 1 0)
  obtain ⟨p11, n11, e11, a11, z11, w11⟩ := pn (X 1 1)
  obtain ⟨p12, n12, e12, a12, z12, w12⟩ := pn (X 1 2)
  obtain ⟨p13, n13, e13, a13, z13, w13⟩ := pn (X 1 3)
  obtain ⟨p20, n20, e20, a20, z20, w20⟩ := pn (X 2 0)
  obtain ⟨p21, n21, e21, a21, z21, w21⟩ := pn (X 2 1)
  obtain ⟨p22, n22, e22, a22, z22, w22⟩ := pn (X 2 2)
  obtain ⟨p23, n23, e23, a23, z23, w23⟩ := pn (X 2 3)
  obtain ⟨p30, n30, e30, a30, z30, w30⟩ := pn (X 3 0)
  obtain ⟨p31, n31, e31, a31, z31, w31⟩ := pn (X 3 1)
  obtain ⟨p32, n32, e32, a32, z32, w32⟩ := pn (X 3 2)
  obtain ⟨p33, n33, e33, a33, z33, w33⟩ := pn (X 3 3)
  -- positive mass on `K` of rows 1, 2 at most 1/2, negative mass at most 1
  have hK : max (X 0 1) 0 + max (X 0 2) 0 + max (X 0 3) 0 + max (X 1 1) 0 + max (X 1 2) 0 + max (X 1 3) 0 ≤ 1 / 2 := by
    linarith
  have hM : max (-X 0 0) 0 + max (-X 0 1) 0 + max (-X 0 2) 0 + max (-X 0 3) 0 + max (-X 1 0) 0 + max (-X 1 1) 0 +
      max (-X 1 2) 0 + max (-X 1 3) 0 ≤ 1 := by linarith
  have hH : 5 / 2 ≤ max (X 0 0) 0 + max (X 1 0) 0 := by linarith
  have hb0 : 1 / 2 ≤ max (X 1 0) 0 := by linarith
  have hbpos : 0 < X 1 0 := by
    by_contra hc; push_neg at hc; have := z10 hc; linarith
  have hβ : max (X 1 0) 0 = X 1 0 := max_eq_left hbpos.le
  have hα : max (X 0 0) 0 = X 0 0 := max_eq_left (hbpos.le.trans hab)
  have hsum : 5 / 2 ≤ X 0 0 + X 1 0 := by linarith
  -- the test `(2, −3, −1, −1)`
  have hT := hG.2 _ s14_data.2.2.2.2.2.2.2.2.2
  have ev : ∀ k, ∑ r : Fin 4, ((toV [2, -3, -1, -1] r : ℤ) : ℝ) * X r k = 2 * X 0 k - 3 * X 1 k - X 2 k - X 3 k := by
    intro k; simp [toV, Fin.sum_univ_four]; ring
  simp only [tv, ev, Fin.sum_univ_four] at hT
  have c1 := ab_a (X 0 1) (X 1 1) (X 2 1) (X 3 1)
  have c2 := ab_a (X 0 2) (X 1 2) (X 2 2) (X 3 2)
  have c3 := ab_a (X 0 3) (X 1 3) (X 2 3) (X 3 3)
  have c0 := ab_b (X 0 0) (X 1 0) (X 2 0) (X 3 0)
  have hβ2 : X 1 0 ≤ 2 / 3 := by
    rcases le_total (3 * X 1 0) (2 * X 0 0) with hc | hc
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * X 0 0 - 3 * X 1 0)] at c0
      rw [abs_of_pos (hbpos.trans_le hab)] at N0; rw [abs_of_pos hbpos] at N1
      linarith
    · rw [abs_of_nonpos (by linarith : 2 * X 0 0 - 3 * X 1 0 ≤ 0)] at c0
      rw [abs_of_pos (hbpos.trans_le hab)] at N0; rw [abs_of_pos hbpos] at N1
      linarith
  refine ⟨by linarith, by linarith, hβ2, ?_, ?_⟩
  · by_contra hc; push_neg at hc
    have := w11 hc.1; have := w12 hc.2.1; have := w13 hc.2.2; linarith
  · by_contra hc; push_neg at hc
    have := z11 hc.1; have := z12 hc.2.1; have := z13 hc.2.2; linarith

/-! ## The case `𝓔₁` -/

theorem mask_lt : ∀ u : Fin 4 → Bool, mask u < 16 := by decide
theorem mask_even : ∀ u : Fin 4 → Bool, u 0 = false → mask u = 2 * (mask u / 2) ∧ mask u / 2 < 8 := by decide
theorem mask_row1 : ∀ u : Fin 4 → Bool, u 0 = false → u 1 = true → u 2 = false → mask u = 2 ∨ mask u = 10 := by
  decide

lemma mem_single {m0 m1 m2 m3 : ℕ} (h0 : m0 = 2 * (m0 / 2) ∧ m0 / 2 < 8) (h1 : m1 = 2 ∨ m1 = 10) (h2 : m2 < 16)
    (h3 : m3 < 16) (h23 : m2 ≤ m3) : [m0, m1, m2, m3] ∈ cases14a := by
  rw [cases14a_eq]
  simp only [single14, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨m0 / 2, h0.2, m1, h1, m2, h2, m3, ⟨h3, h23⟩, ?_⟩
  rw [← h0.1]

theorem box14a_spec : ∀ i < 64, g box14a i = if i = 1 then 7689557 else if i = 17 then 2097152 else
    if i = 30 then 5592405 else g (initBox [15, 15, 15, 15]) i := by decide +kernel

theorem init15 : initOK [15, 15, 15, 15] = true := by decide +kernel

theorem bits_1_14 : Nat.testBit 1 0 = true ∧ Nat.testBit 1 1 = false ∧ Nat.testBit 1 2 = false ∧
    Nat.testBit 1 3 = false ∧ Nat.testBit 14 0 = false ∧ Nat.testBit 14 1 = true ∧ Nat.testBit 14 2 = true ∧
    Nat.testBit 14 3 = true := by decide

lemma Mi_1 (X : Mat) : Mi X 1 = |X 0 0| := by simp [Mi, M, Fin.sum_univ_four, bits_1_14]
lemma Mi_17 (X : Mat) : Mi X 17 = |X 1 0| := by simp [Mi, M, Fin.sum_univ_four, bits_1_14]
lemma Mi_30 (X : Mat) : Mi X 30 = |X 1 1| + |X 1 2| + |X 1 3| := by
  simp [Mi, M, Fin.sum_univ_four, bits_1_14]

lemma supp15 (X : Mat) : SuppOK [15, 15, 15, 15] X := fun r j hb => by
  exfalso; fin_cases r <;> fin_cases j <;> simp at hb <;> exact absurd hb (by decide)

lemma signOK_masks (X : Mat) : SignOK [mask fun k => decide (X 0 k < 0), mask fun k => decide (X 1 k < 0),
    mask fun k => decide (X 2 k < 0), mask fun k => decide (X 3 k < 0)] X := by
  intro r j
  fin_cases r <;>
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, List.getD_cons_zero, List.getD_cons_succ,
      mask_bit, decide_eq_true_eq]
    split_ifs with hc
    · exact hc.le
    · exact not_lt.mp hc

lemma fact14_parts (hrun : fact14 = true) : (∀ c ∈ cases14a, (runOne14 (prob14 1 81 c)).1 = true) ∧
    (∀ c ∈ cases14b, (runOne14 (prob14 2 81 c)).1 = true) := by
  simp only [fact14, Bool.and_eq_true, List.all_eq_true] at hrun; exact hrun

/-- The search of `𝓔₁`, for a matrix in normal form. -/
theorem search1 {X : Mat} (hG : Good14 X) (h : Valid X s0 t14) (hα : 11 / 6 ≤ X 0 0) (hβ1 : 1 / 2 ≤ X 1 0)
    (hβ2 : X 1 0 ≤ 2 / 3) (hn : X 1 1 < 0) (hp : 0 < X 1 2)
    (h23 : (mask fun k => decide (X 2 k < 0)) ≤ mask fun k => decide (X 3 k < 0)) (hrun : fact14 = true) :
    (81 * 5 : ℝ) < 100 * |X.det| := by
  set c := [mask fun k => decide (X 0 k < 0), mask fun k => decide (X 1 k < 0),
    mask fun k => decide (X 2 k < 0), mask fun k => decide (X 3 k < 0)]
  have hc : c ∈ cases14a := mem_single (mask_even _ (by simp; linarith)) (mask_row1 _ (by simp; linarith)
    (by simp; linarith) (by simp; linarith)) (mask_lt _) (mask_lt _) h23
  have N1 := norms_of hG 1
  rw [abs_of_pos (by linarith : (0 : ℝ) < X 1 0)] at N1
  refine search14_sound (split := 1) hG.1 (signOK_masks X) (fun r hr => by
      interval_cases r <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> exact mask_lt _)
    (fun c hc => by linarith [hG.2 c hc]) ?_ ?_ ?_ ((fact14_parts hrun).1 c hc)
  · rw [cutF_cv, mask_facts.1, mask_facts.2.2.2.1]; exact h.1
  · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), cutF_cv, mask_facts.2.1, mask_facts.2.2.2.2]; exact h.2
  · have e : (prob14 1 81 c).2 = box14a := by simp [prob14]
    intro i hi
    rw [e, box14a_spec i hi]
    have hI := inv_initBox init15 hG.1 (supp15 X) i hi
    split_ifs with h1 h17 h30
    · subst h1; rw [Mi_1, abs_of_pos (by linarith : (0 : ℝ) < X 0 0)]; norm_num; linarith
    · subst h17; rw [Mi_17, abs_of_pos (by linarith : (0 : ℝ) < X 1 0)]; norm_num; linarith
    · subst h30; rw [Mi_30]; norm_num; linarith
    · exact hI

lemma valid_eq {X : Mat} {σ τ σ' τ' : Fin 4 → Bool} (h : Valid X σ τ) (h1 : σ = σ') (h2 : τ = τ') : Valid X σ' τ' := by
  subst h1 h2; exact h

/-- Normal form for `𝓔₁`: Lemma D2-14hand (2), a column permutation and a row swap. -/
theorem close1 {Y : Mat} (hG : Good14 Y) (h : Valid Y s0 t14) (hab : Y 1 0 ≤ Y 0 0) (hrun : fact14 = true) :
    (81 * 5 : ℝ) < 100 * |Y.det| := by
  obtain ⟨hα, hβ1, hβ2, hneg, hpos⟩ := hand2 hG h hab
  obtain ⟨a, ha0, ha⟩ : ∃ a : Fin 4, a ≠ 0 ∧ Y 1 a < 0 := by
    rcases hneg with h' | h' | h'
    · exact ⟨1, by decide, h'⟩
    · exact ⟨2, by decide, h'⟩
    · exact ⟨3, by decide, h'⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b : Fin 4, b ≠ 0 ∧ 0 < Y 1 b := by
    rcases hpos with h' | h' | h'
    · exact ⟨1, by decide, h'⟩
    · exact ⟨2, by decide, h'⟩
    · exact ⟨3, by decide, h'⟩
  have hab' : a ≠ b := by rintro rfl; linarith
  obtain ⟨π, hπ0, hπ1, hπ2, hπt⟩ := perm_ab a b ha0 hb0 hab'
  set Y1 := colMove π (fun k => (sg ((fun _ => false) k) : ℝ)) Y
  have G1 : Good14 Y1 := good_col hG π _
  have V1 : Valid Y1 s0 t14 := valid_eq (valid_col h π _) (perm_s0 π) hπt
  have D1 : |Y1.det| = |Y.det| := det_col Y π _
  have e : ∀ r k, Y1 r k = Y r (π k) := fun r k => by simp [Y1, colMove, sg]
  rw [← D1]
  by_cases h23 : (mask fun k => decide (Y1 2 k < 0)) ≤ mask fun k => decide (Y1 3 k < 0)
  · exact search1 G1 V1 (by rw [e, hπ0]; exact hα) (by rw [e, hπ0]; exact hβ1) (by rw [e, hπ0]; exact hβ2)
      (by rw [e, hπ1]; exact ha) (by rw [e, hπ2]; exact hb) h23 hrun
  · set Y2 := rowMove (Equiv.swap 2 3) one4 Y1
    have e2 : ∀ r k, Y2 r k = Y1 (Equiv.swap 2 3 r) k := fun r k => by simp [Y2, rowMove, one4]
    have := search1 (X := Y2) (rowMove_good G1 one4_abs s14_data.2.2.2.2.2.1) (valid_sw23 V1)
      (by rw [e2, e, hπ0]; exact hα) (by rw [e2, e, hπ0]; exact hβ1) (by rw [e2, e, hπ0]; exact hβ2)
      (by rw [e2, e, hπ1]; exact ha) (by rw [e2, e, hπ2]; exact hb) (by simp only [e2]; simp; omega) hrun
    rwa [rowMove_det _ one4_abs] at this

/-- **Steps for `|H|` odd**: the third map, normalisation, then `close1`. -/
theorem odd_close {Y : Mat} {σ τ : Fin 4 → Bool} (hG : Good14 Y) (h : Valid Y σ τ)
    (hc : cntH σ τ = 1 ∨ cntH σ τ = 3) (hrun : fact14 = true) : (81 * 5 : ℝ) < 100 * |Y.det| := by
  suffices one : ∀ {Y : Mat} {σ τ : Fin 4 → Bool}, Good14 Y → Valid Y σ τ → cntH σ τ = 1 →
      (81 * 5 : ℝ) < 100 * |Y.det| by
    rcases hc with hc | hc
    · exact one hG h hc
    · have := one (rowMove_good hG gB_abs s14_data.2.2.2.2.2.2.1) (valid_B h) (by rw [cnt_B, hc])
      rwa [rowMove_det _ gB_abs] at this
  intro Y σ τ hG h hc
  set Y1 := colMove 1 (fun k => (sg (σ k) : ℝ)) Y
  have V1 : Valid Y1 s0 (fun k => xor (τ k) (σ k)) := valid_eq (valid_col h 1 σ) (xor_self_fun σ) (by funext k; simp)
  obtain ⟨π, hπ⟩ := perm_one _ (by rw [cnt_norm, hc])
  set Y2 := colMove π (fun k => (sg ((fun _ => false) k) : ℝ)) Y1
  have G2 : Good14 Y2 := good_col (good_col hG 1 σ) π _
  have V2 : Valid Y2 s0 t14 := valid_eq (valid_col V1 π _) (perm_s0 π) hπ
  have D2 : |Y2.det| = |Y.det| := by rw [det_col, det_col]
  rw [← D2]
  by_cases hab : Y2 1 0 ≤ Y2 0 0
  · exact close1 G2 V2 hab hrun
  · have := close1 (Y := rowMove (Equiv.swap 0 1) one4 Y2) (rowMove_good G2 one4_abs s14_data.2.2.2.2.1)
      (valid_sw01 V2) (by simp [rowMove, one4]; linarith) hrun
    rwa [rowMove_det _ one4_abs] at this

/-! ## The case `𝓔₂`: orbit words -/

/-- A generator keeps `(σ, τ) = (1, (1, 1, −1, −1))`, directly or through the third map. -/
def genOK (g : Gen) : Bool :=
  let γ : Fin 4 → ℤ := fun r => sg (g.gn r)
  let tr : (Fin 4 → Bool) → Fin 4 → Bool := fun s k => xor (s (g.tau k)) (g.en k)
  (decide (rowTest g.pi γ cu = cu) && decide (rowTest g.pi γ cw = cw) && decide (tr s0 = s0) &&
      decide (tr t12 = t12)) ||
    (decide (rowTest g.pi γ cu = -cw) && decide (rowTest g.pi γ cw = cu) && decide (tr (fun k => !t12 k) = s0) &&
      decide (tr s0 = t12))

theorem gens_ok : (g0 :: gens14).all genOK = true := by decide +kernel

lemma valid_mv_of {g : Gen} (hg : genOK g = true) {Y : Mat} (h : Valid Y s0 t12) : Valid (mv g Y) s0 t12 := by
  simp only [genOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  unfold mv
  rcases hg with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact valid_eq (valid_col (valid_row h h1 h2) g.tau g.en) h3 h4
  · exact valid_eq (valid_col (valid_rowB h h1 h2) g.tau g.en) h3 h4

lemma valid_word (w : List ℕ) : ∀ {Y : Mat}, Valid Y s0 t12 → Valid (applyM gens14 w Y) s0 t12 := by
  have hc := gens_ok
  simp only [List.all_eq_true] at hc
  unfold applyM
  induction w with
  | nil => intro Y h; exact h
  | cons i w ih => intro Y h; exact ih (valid_mv_of (hc _ (getD_mem gens14 i)) h)

theorem ins_ex : ∀ (u : Fin 4 → Bool) (r : Fin 4), u r = false → ∃ t < 8, ins r t = mask u := by decide

theorem cases14b_lt : ∀ c ∈ cases14b, ∀ r < 4, c.getD r 0 < 16 := by decide +kernel

lemma pat14_sound {c : List ℕ} {X : Mat} (h : PatOK (pat14 c) X) : SignOK c X := by
  intro r j
  obtain ⟨-, h1, h2⟩ := h r j
  simp only [pat14] at h1 h2
  split_ifs with hb
  · exact h1 hb
  · exact h2 (by simpa using hb)

/-- A frame with positive diagonal: an orbit word and the search of `𝓔₂`. -/
theorem close_diag {X : Mat} (hG : Good14 X) (h : Valid X s0 t12) (hd : ∀ r, 0 < X r r) (hrun : fact14 = true) :
    (81 * 5 : ℝ) < 100 * |X.det| := by
  have hu : ∀ r, decide (X r r < 0) = false := fun r => by simp [not_lt.mpr (hd r).le]
  obtain ⟨t0, ht0, e0⟩ := ins_ex (fun k => decide (X 0 k < 0)) 0 (hu 0)
  obtain ⟨t1, ht1, e1⟩ := ins_ex (fun k => decide (X 1 k < 0)) 1 (hu 1)
  obtain ⟨t2, ht2, e2⟩ := ins_ex (fun k => decide (X 2 k < 0)) 2 (hu 2)
  obtain ⟨t3, ht3, e3⟩ := ins_ex (fun k => decide (X 3 k < 0)) 3 (hu 3)
  have hw := words_ok14
  simp only [wordsOK14, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hlen, hm⟩ := hw t0 ht0 t1 ht1 t2 ht2 t3 ht3
  set e := (words14.getD t0 []).getD (64 * t1 + 8 * t2 + t3) (0, [])
  have hrow : ∀ r : Fin 4, [ins 0 t0, ins 1 t1, ins 2 t2, ins 3 t3].getD r 0 = mask fun k => decide (X r k < 0) := by
    intro r; fin_cases r
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  have hP : PatOK (pat14 [ins 0 t0, ins 1 t1, ins 2 t2, ins 3 t3]) X := by
    intro r k
    refine ⟨fun h => absurd h (by simp [pat14]), fun hb => ?_, fun hb => ?_⟩ <;>
      simp only [pat14, hrow, mask_bit, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hb
    · exact hb.le
    · exact hb
  obtain ⟨hP', hG', hd'⟩ := word_sound s14_data.2.2.2.2.2.2.2.1 e.2 hP hG
  have hQ := matchB_sound hm hP'
  set c := cases14b.getD e.1 []
  have hc : c ∈ cases14b := by
    simp only [c, List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem _
  rw [← hd']
  refine search14_sound (split := 2) hG'.1 (pat14_sound hQ) (cases14b_lt c hc) (fun d hd => by linarith [hG'.2 d hd])
    ?_ ?_ ?_ ((fact14_parts hrun).2 c hc)
  · rw [cutF_cv, mask_facts.1, mask_facts.2.2.2.1]; exact (valid_word e.2 h).1
  · rw [show (if (2 : ℕ) = 1 then 14 else 12) = 12 from rfl, cutF_cv, mask_facts.2.2.1, mask_facts.2.2.2.2]
    exact (valid_word e.2 h).2
  · have e' : (prob14 2 81 c).2 = initBox [15, 15, 15, 15] := by simp [prob14]
    rw [e']; exact inv_initBox init15 hG'.1 (supp15 _)

lemma two_by_two {a b c d : ℝ} (r0 : 0 < a ∨ 0 < b) (r1 : 0 < c ∨ 0 < d) (k0 : 0 < a ∨ 0 < c) (k1 : 0 < b ∨ 0 < d) :
    (0 < a ∧ 0 < d) ∨ (0 < b ∧ 0 < c) := by
  by_cases ha : 0 < a
  · by_cases hd : 0 < d
    · exact Or.inl ⟨ha, hd⟩
    · exact Or.inr ⟨k1.resolve_right hd, r1.resolve_right hd⟩
  · exact Or.inr ⟨r0.resolve_left ha, k0.resolve_left ha⟩

/-- **Step 3**: `u > 0`, `H = {1, 2}`; positive entries in the diagonal blocks, then a positive diagonal. -/
theorem close2 {X : Mat} (hG : Good14 X) (h : Valid X s0 t12) (c0 : 0 < X 0 0 + X 1 0) (c1 : 0 < X 0 1 + X 1 1)
    (c2 : 0 < X 2 2 + X 3 2) (c3 : 0 < X 2 3 + X 3 3) (hrun : fact14 = true) : (81 * 5 : ℝ) < 100 * |X.det| := by
  have hr : (0 < X 0 0 ∨ 0 < X 0 1) ∧ (0 < X 1 0 ∨ 0 < X 1 1) ∧ (0 < X 2 2 ∨ 0 < X 2 3) ∧
      (0 < X 3 2 ∨ 0 < X 3 3) := by
    obtain ⟨hs, ht⟩ := valid_s0_t12 h
    have N := norms_of hG
    have N0 := N 0; have N1 := N 1; have N2 := N 2; have N3 := N 3
    obtain ⟨p00, n00, e00, a00, z00, w00⟩ := pn (X 0 0)
    obtain ⟨p01, n01, e01, a01, z01, w01⟩ := pn (X 0 1)
    obtain ⟨p02, n02, e02, a02, z02, w02⟩ := pn (X 0 2)
    obtain ⟨p03, n03, e03, a03, z03, w03⟩ := pn (X 0 3)
    obtain ⟨p10, n10, e10, a10, z10, w10⟩ := pn (X 1 0)
    obtain ⟨p11, n11, e11, a11, z11, w11⟩ := pn (X 1 1)
    obtain ⟨p12, n12, e12, a12, z12, w12⟩ := pn (X 1 2)
    obtain ⟨p13, n13, e13, a13, z13, w13⟩ := pn (X 1 3)
    obtain ⟨p20, n20, e20, a20, z20, w20⟩ := pn (X 2 0)
    obtain ⟨p21, n21, e21, a21, z21, w21⟩ := pn (X 2 1)
    obtain ⟨p22, n22, e22, a22, z22, w22⟩ := pn (X 2 2)
    obtain ⟨p23, n23, e23, a23, z23, w23⟩ := pn (X 2 3)
    obtain ⟨p30, n30, e30, a30, z30, w30⟩ := pn (X 3 0)
    obtain ⟨p31, n31, e31, a31, z31, w31⟩ := pn (X 3 1)
    obtain ⟨p32, n32, e32, a32, z32, w32⟩ := pn (X 3 2)
    obtain ⟨p33, n33, e33, a33, z33, w33⟩ := pn (X 3 3)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (by_contra hc; push_neg at hc)
    · have := z00 hc.1; have := z01 hc.2; linarith
    · have := z10 hc.1; have := z11 hc.2; linarith
    · have := z22 hc.1; have := z23 hc.2; linarith
    · have := z32 hc.1; have := z33 hc.2; linarith
  have k0 : 0 < X 0 0 ∨ 0 < X 1 0 := by by_contra hc; push_neg at hc; linarith
  have k1 : 0 < X 0 1 ∨ 0 < X 1 1 := by by_contra hc; push_neg at hc; linarith
  have k2 : 0 < X 2 2 ∨ 0 < X 3 2 := by by_contra hc; push_neg at hc; linarith
  have k3 : 0 < X 2 3 ∨ 0 < X 3 3 := by by_contra hc; push_neg at hc; linarith
  have B1 := two_by_two hr.1 hr.2.1 k0 k1
  have B2 := two_by_two hr.2.2.1 hr.2.2.2 k2 k3
  -- the column swaps `12` and `34`, as needed
  have sw : ∀ (p : Equiv.Perm (Fin 4)), (fun k => xor (t12 (p k)) false) = t12 → ∀ {Z : Mat}, Good14 Z →
      Valid Z s0 t12 → Good14 (colMove p (fun k => (sg ((fun _ => false) k) : ℝ)) Z) ∧
        Valid (colMove p (fun k => (sg ((fun _ => false) k) : ℝ)) Z) s0 t12 ∧
        |(colMove p (fun k => (sg ((fun _ => false) k) : ℝ)) Z).det| = |Z.det| ∧
        ∀ r k, colMove p (fun k => (sg ((fun _ => false) k) : ℝ)) Z r k = Z r (p k) :=
    fun p hp Z hZ hV => ⟨good_col hZ p _, valid_eq (valid_col hV p _) (perm_s0 p) hp, det_col Z p _,
      fun r k => by simp [colMove, sg]⟩
  have sw2 : ∀ {Z : Mat}, Good14 Z → Valid Z s0 t12 → (0 < Z 2 2 ∧ 0 < Z 3 3) ∨ (0 < Z 2 3 ∧ 0 < Z 3 2) →
      ∃ Z' : Mat, Good14 Z' ∧ Valid Z' s0 t12 ∧ |Z'.det| = |Z.det| ∧ 0 < Z' 2 2 ∧ 0 < Z' 3 3 ∧
        (∀ r, Z' r 0 = Z r 0) ∧ ∀ r, Z' r 1 = Z r 1 := by
    intro Z hZ hV hB
    rcases hB with hB | hB
    · exact ⟨Z, hZ, hV, rfl, hB.1, hB.2, fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨a1, a2, a3, a4⟩ := sw _ perm_t12.2 hZ hV
      exact ⟨_, a1, a2, a3, by rw [a4]; exact hB.1, by rw [a4]; exact hB.2, fun r => by rw [a4]; rfl,
        fun r => by rw [a4]; rfl⟩
  obtain ⟨X1, G1, V1, D1, d0, d1, f2, f3⟩ : ∃ X1 : Mat, Good14 X1 ∧ Valid X1 s0 t12 ∧ |X1.det| = |X.det| ∧
      0 < X1 0 0 ∧ 0 < X1 1 1 ∧ (∀ r, X1 r 2 = X r 2) ∧ ∀ r, X1 r 3 = X r 3 := by
    rcases B1 with hB | hB
    · exact ⟨X, hG, h, rfl, hB.1, hB.2, fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨a1, a2, a3, a4⟩ := sw _ perm_t12.1 hG h
      exact ⟨_, a1, a2, a3, by rw [a4]; exact hB.1, by rw [a4]; exact hB.2, fun r => by rw [a4]; rfl,
        fun r => by rw [a4]; rfl⟩
  obtain ⟨X2, G2, V2, D2, d2, d3, f0, f1⟩ := sw2 G1 V1 (by simp only [f2, f3]; exact B2)
  rw [← D1, ← D2]
  refine close_diag G2 V2 (fun r => ?_) hrun
  fin_cases r
  · simp only [Fin.zero_eta, f0]; exact d0
  · simp only [Fin.mk_one, f1]; exact d1
  · exact d2
  · exact d3

/-! ## Assembly -/

lemma cv_sign (c : Fin 4 → ℤ) (Y : Mat) :
    cv c (sgv fun k => decide (∑ r : Fin 4, (c r : ℝ) * Y r k < 0)) Y = tv c Y := by
  unfold cv tv sgv sg
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ∑ r : Fin 4, (c r : ℝ) * Y r k < 0
  · simp [hk, abs_of_neg hk]
  · simp [hk, abs_of_nonneg (not_lt.mp hk)]

lemma cv_update {c : Fin 4 → ℤ} {Y : Mat} {k : Fin 4} (hk : ∑ r : Fin 4, (c r : ℝ) * Y r k = 0)
    (s : Fin 4 → Bool) (b : Bool) : cv c (sgv (Function.update s k b)) Y = cv c (sgv s) Y := by
  unfold cv sgv
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · subst hj; rw [hk]; simp
  · rw [Function.update_of_ne hj]

lemma sg_self (x : ℝ) : ((sg (decide (x < 0)) : ℤ) : ℝ) * x = |x| := by
  by_cases h : x < 0
  · simp [sg, h, abs_of_neg h]
  · simp [sg, h, abs_of_nonneg (not_lt.mp h)]

lemma col_pos (x y : ℝ) (s t : Bool) (hx : x ≠ 0) (hs : s = decide (x < 0)) (ht : t = decide (y < 0)) :
    (xor t s = false → 0 < ((sg s : ℤ) : ℝ) * (x + 2 * y)) ∧ (xor t s = true → 0 < ((sg s : ℤ) : ℝ) * (2 * x - y)) := by
  subst hs ht
  rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_ge y 0 with h2 | h2
  · simp [sg, h1, h2]; linarith
  · simp [sg, h1, not_lt.mpr h2]; linarith
  · simp [sg, h2, not_lt.mpr h1.le]; linarith
  · simp [sg, not_lt.mpr h1.le, not_lt.mpr h2]; linarith

/-- **The three steps**: a frame with frame lattice `Γ₁₄` (tests and `‖5u‖, ‖5w‖ ≥ 10`) has `|det| > 81/20`. -/
theorem s14_main {Y : Mat} (hG : Good14 Y) (hu : 10 ≤ tv cu Y) (hw : 10 ≤ tv cw Y) (hrun : fact14 = true) :
    (81 * 5 : ℝ) < 100 * |Y.det| := by
  set U : Fin 4 → ℝ := fun k => ∑ r : Fin 4, (cu r : ℝ) * Y r k
  set W : Fin 4 → ℝ := fun k => ∑ r : Fin 4, (cw r : ℝ) * Y r k
  set σ : Fin 4 → Bool := fun k => decide (U k < 0)
  set τ : Fin 4 → Bool := fun k => decide (W k < 0)
  have hV : Valid Y σ τ := ⟨by rw [cv_sign]; exact hu, by rw [cv_sign]; exact hw⟩
  have hle := cnt_le σ τ
  rcases (by omega : cntH σ τ = 0 ∨ cntH σ τ = 4 ∨ cntH σ τ = 1 ∨ cntH σ τ = 3 ∨ cntH σ τ = 2) with h | h | h | h | h
  · exact (not_extreme hG hV (Or.inl h)).elim
  · exact (not_extreme hG hV (Or.inr h)).elim
  · exact odd_close hG hV (Or.inl h) hrun
  · exact odd_close hG hV (Or.inr h) hrun
  -- `|H| = 2`: a vanishing coordinate of `u` or `w` changes `|H|` by one
  by_cases hz : ∃ k, U k = 0
  · obtain ⟨k, hk⟩ := hz
    exact odd_close hG (σ := Function.update σ k (!σ k)) ⟨by rw [cv_update hk]; exact hV.1, hV.2⟩
      (cnt_flipσ σ τ k h) hrun
  by_cases hz' : ∃ k, W k = 0
  · obtain ⟨k, hk⟩ := hz'
    exact odd_close hG (τ := Function.update τ k (!τ k)) ⟨hV.1, by rw [cv_update hk]; exact hV.2⟩
      (cnt_flipτ σ τ k h) hrun
  push_neg at hz hz'
  -- normalise: `u > 0`, `H = {1, 2}`
  set Y1 := colMove 1 (fun k => (sg (σ k) : ℝ)) Y
  have V1 : Valid Y1 s0 (fun k => xor (τ k) (σ k)) := valid_eq (valid_col hV 1 σ) (xor_self_fun σ) (by funext k; simp)
  obtain ⟨π, hπ⟩ := perm_two _ (by rw [cnt_norm, h])
  set Y2 := colMove π (fun k => (sg ((fun _ => false) k) : ℝ)) Y1
  have G2 : Good14 Y2 := good_col (good_col hG 1 σ) π _
  have V2 : Valid Y2 s0 t12 := valid_eq (valid_col V1 π _) (perm_s0 π) hπ
  have D2 : |Y2.det| = |Y.det| := by rw [det_col, det_col]
  have key : ∀ j, (t12 j = false → 0 < Y2 0 j + Y2 1 j) ∧ (t12 j = true → 0 < Y2 2 j + Y2 3 j) := by
    intro j
    have hj := congrFun hπ j
    simp only [Bool.xor_false] at hj
    have hc := col_pos (U (π j)) (W (π j)) (σ (π j)) (τ (π j)) (hz _) rfl rfl
    rw [hj] at hc
    have e2 : ∀ r, Y2 r j = (sg (σ (π j)) : ℝ) * Y r (π j) := fun r => by simp [Y2, Y1, colMove, sg]
    have eU : U (π j) = Y 0 (π j) + Y 1 (π j) + 2 * Y 2 (π j) + 2 * Y 3 (π j) := by
      simp [U, cu, Fin.sum_univ_four]; try ring
    have eW : W (π j) = 2 * Y 0 (π j) + 2 * Y 1 (π j) - Y 2 (π j) - Y 3 (π j) := by
      simp [W, cw, Fin.sum_univ_four]; try ring
    rw [e2, e2, e2, e2]
    rw [eU, eW] at hc
    generalize ((sg (σ (π j)) : ℤ) : ℝ) = sj at hc ⊢
    constructor
    · intro ht; have := hc.1 ht; linarith
    · intro ht; have := hc.2 ht; linarith
  rw [← D2]
  exact close2 G2 V2 ((key 0).1 rfl) ((key 1).1 rfl) ((key 2).2 rfl) ((key 3).2 rfl) hrun

/-- A frame with frame lattice `Γ₁₄` and the run fact give `|det Y| > 81/20`. -/
theorem s14_det {B Y : Mat} (hB : Admissible B) (hY : IsFrame B Y) (he : frameLat B Y = stratumLat 14)
    (hrun : fact14 = true) : 5 * (81 / 100) < |Y.det| := by
  obtain ⟨hp, hT, hu, hw, -⟩ := s14_data
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT
  have hG : Good14 Y := ⟨fun r => (hY.2 r).2, fun c hc => by
    have := passes_of_frame hB hY he (hT c hc).1 (hT c hc).2; rwa [hp] at this⟩
  have hu' := passes_of_frame hB hY he hu (by decide)
  have hw' := passes_of_frame hB hY he hw (by decide)
  rw [hp] at hu' hw'
  have hu'' : 10 ≤ tv cu Y := by push_cast at hu'; exact (by linarith : (10 : ℝ) ≤ tv ![1, 1, 2, 2] Y)
  have hw'' : 10 ≤ tv cw Y := by push_cast at hw'; exact (by linarith : (10 : ℝ) ≤ tv ![2, 2, -1, -1] Y)
  have := s14_main hG hu'' hw'' hrun
  linarith

/-- **Proposition D2-masses, stratum 14** [Lean, from the run fact `fact14`]. -/
theorem prop_D2_s14 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (hst : InStratum B X 14)
    (hrun : fact14 = true) : 81 / 100 < |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hd := abs_det_frame hB.1 hY he
  have := s14_det hB hY he hrun
  rw [hd, s14_data.1] at this
  push_cast at this
  linarith

end CrossPolytope

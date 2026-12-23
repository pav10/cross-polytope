import CrossPolytope.Frames

/-!
# Column Hermite normal form of 4×4 integer matrices

For an integer matrix `U` with `det U ≠ 0` there are integer matrices `H`, `N`, `N'` with `H = U N'`, `U = H N`
(so `H` and `U` have the same column lattice), and `H` lower triangular with positive diagonal and
`0 ≤ H i j < H i i` for `j < i` (`IsHNF`).

Proof. Let `M = U ℤ⁴` (column lattice) and `M_k = {y ∈ M | y_i = 0 for i < k}`. The least positive `k`-th
coordinate `d_k` of a vector of `M_k` exists, since `|det U| e_k ∈ M_k`, and it divides every `k`-th coordinate
of `M_k` (Euclid). Vectors `b_k ∈ M_k` with `(b_k)_k = d_k`, reduced modulo the later ones, are the columns of
`H`. They span `M`: peel off the coordinates `0, 1, 2, 3` in turn.
-/

open Matrix

namespace CrossPolytope

/-- Integer 4×4 matrices. -/
abbrev IMat := Matrix (Fin 4) (Fin 4) ℤ

/-- Column Hermite normal form. -/
def IsHNF (H : IMat) : Prop :=
  (∀ i j : Fin 4, i < j → H i j = 0) ∧ (∀ i : Fin 4, 0 < H i i) ∧
    ∀ i j : Fin 4, j < i → 0 ≤ H i j ∧ H i j < H i i

section HNF

variable (U : IMat)

/-- The column lattice `U ℤ⁴`. -/
def colLat : Set (Fin 4 → ℤ) := Set.range fun n => U *ᵥ n

variable {U}

lemma colLat_sub {y z : Fin 4 → ℤ} (hy : y ∈ colLat U) (hz : z ∈ colLat U) : y - z ∈ colLat U := by
  obtain ⟨a, rfl⟩ := hy; obtain ⟨b, rfl⟩ := hz; exact ⟨a - b, mulVec_sub _ _ _⟩

lemma colLat_smul (m : ℤ) {y : Fin 4 → ℤ} (hy : y ∈ colLat U) : m • y ∈ colLat U := by
  obtain ⟨a, rfl⟩ := hy; exact ⟨m • a, mulVec_smul _ _ _⟩

variable (U)

/-- `M_k`: vectors of the column lattice whose coordinates `i < k` vanish. -/
def Mk (k : ℕ) : Set (Fin 4 → ℤ) := {y | y ∈ colLat U ∧ ∀ i : Fin 4, (i : ℕ) < k → y i = 0}

variable {U}

lemma Mk_mono {k k' : ℕ} (h : k ≤ k') {y : Fin 4 → ℤ} (hy : y ∈ Mk U k') : y ∈ Mk U k :=
  ⟨hy.1, fun i hi => hy.2 i (lt_of_lt_of_le hi h)⟩

/-- `y - m w ∈ M_k` for `y, w ∈ M_k`. -/
lemma Mk_sub_smul {k : ℕ} {y w : Fin 4 → ℤ} (hy : y ∈ Mk U k) (hw : w ∈ Mk U k) (m : ℤ) :
    y - m • w ∈ Mk U k :=
  ⟨colLat_sub hy.1 (colLat_smul m hw.1), fun i hi => by simp [hy.2 i hi, hw.2 i hi]⟩

lemma exists_pos (hU : U.det ≠ 0) (k : Fin 4) :
    ∃ n : ℕ, 0 < n ∧ ∃ y ∈ Mk U k, y k = n := by
  have hmem : U.det • (Pi.single k 1 : Fin 4 → ℤ) ∈ colLat U :=
    ⟨U.adjugate *ᵥ Pi.single k 1, by
      show U *ᵥ (U.adjugate *ᵥ _) = _
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩
  have hmem' : |U.det| • (Pi.single k 1 : Fin 4 → ℤ) ∈ colLat U := by
    rcases abs_choice U.det with h | h
    · rwa [h]
    · rw [h, neg_smul]
      have := colLat_sub (⟨0, by simp⟩ : (0 : Fin 4 → ℤ) ∈ colLat U) hmem
      rwa [zero_sub] at this
  refine ⟨U.det.natAbs, Int.natAbs_pos.2 hU, _, ⟨hmem', fun i hi => ?_⟩, ?_⟩
  · have : i ≠ k := fun h => by subst h; exact lt_irrefl _ hi
    simp [this]
  · simp

variable (hU : U.det ≠ 0)
include hU

/-- `d_k`: the least positive `k`-th coordinate of a vector of `M_k`. -/
noncomputable def dk (k : Fin 4) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_pos hU k)

lemma dk_spec (k : Fin 4) : (0 : ℕ) < dk hU k ∧ ∃ y ∈ Mk U k, y k = (dk hU k : ℤ) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_pos hU k)

lemma dk_min (k : Fin 4) {n : ℕ} (hn : n < dk hU k) : ¬ ((0 : ℕ) < n ∧ ∃ y ∈ Mk U k, y k = (n : ℤ)) :=
  @Nat.find_min _ (Classical.decPred _) (exists_pos hU k) n hn

/-- `d_k` divides every `k`-th coordinate of `M_k`. -/
lemma dk_dvd (k : Fin 4) {y : Fin 4 → ℤ} (hy : y ∈ Mk U k) : (dk hU k : ℤ) ∣ y k := by
  obtain ⟨hd, b, hb, hbk⟩ := dk_spec hU k
  set d : ℤ := (dk hU k : ℤ) with hdd
  have hd' : 0 < d := by rw [hdd]; exact_mod_cast hd
  apply Int.dvd_of_emod_eq_zero
  have hmem := Mk_sub_smul hy hb (y k / d)
  have hval : (y - (y k / d) • b) k = y k % d := by
    simp [hbk, Int.emod_def, d, mul_comm]
  have h0 := Int.emod_nonneg (y k) hd'.ne'
  have h1 := Int.emod_lt_of_pos (y k) hd'
  by_contra hne
  apply dk_min hU k (n := (y k % d).toNat) (by omega)
  refine ⟨by omega, _, hmem, ?_⟩
  rw [hval, Int.toNat_of_nonneg h0]

/-- One peeling step: `y - (y_k / d_k) w ∈ M_{k+1}` for `y, w ∈ M_k` with `w_k = d_k`. -/
lemma peel_step (k : Fin 4) {y w : Fin 4 → ℤ} (hy : y ∈ Mk U k) (hw : w ∈ Mk U k)
    (hwk : w k = (dk hU k : ℤ)) : y - (y k / (dk hU k : ℤ)) • w ∈ Mk U (k + 1) := by
  refine ⟨(Mk_sub_smul hy hw _).1, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
  · exact (Mk_sub_smul hy hw _).2 i h
  · have hik : i = k := Fin.ext h
    subst hik
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hwk]
    rw [Int.ediv_mul_cancel (dk_dvd hU i hy), sub_self]

/-- Peeling: a family `c_k ∈ M_k` with `(c_k)_k = d_k` spans the column lattice. -/
theorem peel (c : Fin 4 → Fin 4 → ℤ) (hc : ∀ k : Fin 4, c k ∈ Mk U k ∧ c k k = (dk hU k : ℤ))
    {y : Fin 4 → ℤ}
    (hy : y ∈ colLat U) : ∃ m : Fin 4 → ℤ, y = ∑ k, m k • c k := by
  have h0 : y ∈ Mk U (0 : Fin 4) := ⟨hy, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have h1 := peel_step hU 0 h0 (hc 0).1 (hc 0).2
  set y1 := y - (y 0 / (dk hU 0 : ℤ)) • c 0 with e1
  have h2 := peel_step hU 1 h1 (hc 1).1 (hc 1).2
  set y2 := y1 - (y1 1 / (dk hU 1 : ℤ)) • c 1 with e2
  have h3 := peel_step hU 2 h2 (hc 2).1 (hc 2).2
  set y3 := y2 - (y2 2 / (dk hU 2 : ℤ)) • c 2 with e3
  have h4 := peel_step hU 3 h3 (hc 3).1 (hc 3).2
  set y4 := y3 - (y3 3 / (dk hU 3 : ℤ)) • c 3 with e4
  have hz : y4 = 0 := funext fun i => h4.2 i (by have := i.2; simp)
  clear_value y1 y2 y3 y4
  refine ⟨![y 0 / (dk hU 0 : ℤ), y1 1 / (dk hU 1 : ℤ), y2 2 / (dk hU 2 : ℤ), y3 3 / (dk hU 3 : ℤ)], ?_⟩
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons]
  have : y - ((y 0 / (dk hU 0 : ℤ)) • c 0 + (y1 1 / (dk hU 1 : ℤ)) • c 1 + (y2 2 / (dk hU 2 : ℤ)) • c 2 +
      (y3 3 / (dk hU 3 : ℤ)) • c 3) = y4 := by
    rw [e4, e3, e2, e1]; abel
  rw [hz, sub_eq_zero] at this
  exact this

/-- The vectors `b_k ∈ M_k` with `(b_k)_k = d_k`. -/
noncomputable def bk (k : Fin 4) : Fin 4 → ℤ := (dk_spec hU k).2.choose

lemma bk_spec (k : Fin 4) : bk hU k ∈ Mk U k ∧ bk hU k k = (dk hU k : ℤ) := (dk_spec hU k).2.choose_spec

/-- Reduction of `v` modulo `w` at coordinate `i`. -/
def red (v w : Fin 4 → ℤ) (i : Fin 4) (d : ℤ) : Fin 4 → ℤ := v - (v i / d) • w

omit hU in
lemma red_apply_of_zero {v w : Fin 4 → ℤ} {i i' : Fin 4} {d : ℤ} (h : w i' = 0) :
    red v w i d i' = v i' := by simp [red, h]

omit hU in
lemma red_apply_self {v w : Fin 4 → ℤ} {i : Fin 4} {d : ℤ} (h : w i = d) :
    red v w i d i = v i % d := by simp [red, h, Int.emod_def, mul_comm]

/-- The reduced basis `c_3, …, c_0`. -/
noncomputable def ck : Fin 4 → Fin 4 → ℤ := fun k =>
  let d : Fin 4 → ℤ := fun i => dk hU i
  let c3 := bk hU 3
  let c2 := red (bk hU 2) c3 3 (d 3)
  let c1 := red (red (bk hU 1) c2 2 (d 2)) c3 3 (d 3)
  let c0 := red (red (red (bk hU 0) c1 1 (d 1)) c2 2 (d 2)) c3 3 (d 3)
  ![c0, c1, c2, c3] k

omit hU in
lemma red_mem {k i : ℕ} (hki : k ≤ i) {v w : Fin 4 → ℤ} (hv : v ∈ Mk U k) (hw : w ∈ Mk U i) (j : Fin 4)
    (d : ℤ) : red v w j d ∈ Mk U k := Mk_sub_smul hv (Mk_mono hki hw) _

theorem ck_spec : (∀ k : Fin 4, ck hU k ∈ Mk U k ∧ ck hU k k = (dk hU k : ℤ)) ∧
    ∀ i j : Fin 4, j < i → 0 ≤ ck hU j i ∧ ck hU j i < (dk hU i : ℤ) := by
  have b := bk_spec hU
  have hd : ∀ i, (0 : ℤ) < dk hU i := fun i => by exact_mod_cast (dk_spec hU i).1
  -- membership
  have m3 : bk hU 3 ∈ Mk U 3 := (b 3).1
  have m2 : red (bk hU 2) (bk hU 3) 3 (dk hU 3) ∈ Mk U 2 := red_mem (by norm_num) (b 2).1 m3 _ _
  have m1 : red (red (bk hU 1) (red (bk hU 2) (bk hU 3) 3 (dk hU 3)) 2 (dk hU 2)) (bk hU 3) 3 (dk hU 3)
      ∈ Mk U 1 := red_mem (by norm_num) (red_mem (by norm_num) (b 1).1 m2 _ _) m3 _ _
  have m0 : red (red (red (bk hU 0)
      (red (red (bk hU 1) (red (bk hU 2) (bk hU 3) 3 (dk hU 3)) 2 (dk hU 2)) (bk hU 3) 3 (dk hU 3)) 1 (dk hU 1))
      (red (bk hU 2) (bk hU 3) 3 (dk hU 3)) 2 (dk hU 2)) (bk hU 3) 3 (dk hU 3) ∈ Mk U 0 :=
    red_mem (by norm_num) (red_mem (by norm_num) (red_mem (by norm_num) (b 0).1 m1 _ _) m2 _ _) m3 _ _
  -- vanishing coordinates
  have z : ∀ {k : ℕ} {y : Fin 4 → ℤ}, y ∈ Mk U k → ∀ i : Fin 4, (i : ℕ) < k → y i = 0 :=
    fun hy i hi => hy.2 i hi
  refine ⟨fun k => ?_, fun i j hji => ?_⟩
  · fin_cases k
    · refine ⟨m0, ?_⟩
      simp only [ck]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [red_apply_of_zero (z m3 0 (by norm_num)), red_apply_of_zero (z m2 0 (by norm_num)),
        red_apply_of_zero (z m1 0 (by norm_num)), (b 0).2]
    · refine ⟨m1, ?_⟩
      simp only [ck]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [red_apply_of_zero (z m3 1 (by norm_num)), red_apply_of_zero (z m2 1 (by norm_num)), (b 1).2]
    · refine ⟨m2, ?_⟩
      simp only [ck]
      simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons]
      rw [red_apply_of_zero (z m3 2 (by norm_num)), (b 2).2]
    · refine ⟨m3, ?_⟩
      simp only [ck]
      simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
      exact (b 3).2
  · have e2 : red (bk hU 2) (bk hU 3) 3 (dk hU 3) 2 = dk hU 2 := by
      rw [red_apply_of_zero (z m3 2 (by norm_num)), (b 2).2]
    have e1 : red (red (bk hU 1) (red (bk hU 2) (bk hU 3) 3 (dk hU 3)) 2 (dk hU 2)) (bk hU 3) 3
        (dk hU 3) 1 = dk hU 1 := by
      rw [red_apply_of_zero (z m3 1 (by norm_num)), red_apply_of_zero (z m2 1 (by norm_num)), (b 1).2]
    have hmod : ∀ (x : ℤ) (i : Fin 4), 0 ≤ x % (dk hU i : ℤ) ∧ x % (dk hU i : ℤ) < (dk hU i : ℤ) :=
      fun x i => ⟨Int.emod_nonneg x (hd i).ne', Int.emod_lt_of_pos x (hd i)⟩
    fin_cases i <;> fin_cases j <;> simp at hji <;> simp only [ck] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    -- (i, j) = (1, 0)
    · rw [red_apply_of_zero (z m3 1 (by norm_num)), red_apply_of_zero (z m2 1 (by norm_num)),
        red_apply_self e1]
      exact hmod _ 1
    -- (2, 0)
    · rw [red_apply_of_zero (z m3 2 (by norm_num)), red_apply_self e2]
      exact hmod _ 2
    -- (2, 1)
    · rw [red_apply_of_zero (z m3 2 (by norm_num)), red_apply_self e2]
      exact hmod _ 2
    -- (3, 0)
    · rw [red_apply_self (b 3).2]
      exact hmod _ 3
    -- (3, 1)
    · rw [red_apply_self (b 3).2]
      exact hmod _ 3
    -- (3, 2)
    · rw [red_apply_self (b 3).2]
      exact hmod _ 3

end HNF

/-- **Column Hermite normal form.** -/
theorem exists_hnf (U : IMat) (hU : U.det ≠ 0) :
    ∃ H N N' : IMat, H = U * N' ∧ U = H * N ∧ IsHNF H := by
  obtain ⟨hc, hred⟩ := ck_spec hU
  set c := ck hU
  set H : IMat := Matrix.of fun i j => c j i
  have hHv : ∀ m : Fin 4 → ℤ, H *ᵥ m = ∑ k, m k • c k := by
    intro m; funext i
    simp [H, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose n hn using fun k => (hc k).1.1
  choose m hm using fun j => peel hU c hc (⟨Pi.single j 1, rfl⟩ : U *ᵥ Pi.single j 1 ∈ colLat U)
  refine ⟨H, Matrix.of fun k j => m j k, Matrix.of fun i j => n j i, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    have := congrFun (hn j) i
    simp only [mulVec, dotProduct] at this
    simp [H, Matrix.mul_apply, ← this]
  · ext i j
    have := congrFun (hm j) i
    rw [← hHv] at this
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [this, Matrix.mul_apply]
    simp [mulVec, dotProduct]
  · intro i j hij
    exact (hc j).1.2 i hij
  · intro i
    simp only [H, Matrix.of_apply, (hc i).2]
    exact_mod_cast (dk_spec hU i).1
  · intro i j hji
    simp only [H, Matrix.of_apply, (hc i).2]
    exact hred i j hji

/-- `H` and `U` with the same column lattice have `|det H| = |det U|`. -/
theorem abs_det_eq_of_hnf {U H N N' : IMat} (hU : U.det ≠ 0) (h1 : H = U * N') (h2 : U = H * N) :
    |H.det| = |U.det| := by
  have e : U.det = U.det * (N'.det * N.det) := by
    conv_lhs => rw [h2, h1]
    rw [det_mul, det_mul, mul_assoc]
  have hu : N'.det * N.det = 1 := by
    have := mul_left_cancel₀ hU (e.symm.trans (mul_one _).symm)
    exact this
  rw [h1, det_mul, abs_mul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;> simp [h]

/-- The determinant of a matrix in Hermite normal form is its diagonal product. -/
theorem det_hnf {H : IMat} (hH : IsHNF H) : H.det = H 0 0 * H 1 1 * H 2 2 * H 3 3 := by
  rw [det_of_isLowerTriangular H (fun i j h => hH.1 i j h), Fin.prod_univ_four]

end CrossPolytope

import CrossPolytope.Exclusions
import CrossPolytope.Table4Data

/-!
# Proposition B-forced (paper §5.2)

For the 15 strata of Table 5, the sign graph of `Γ_s` has the components `{1},{2},{3},{4}` or `{1,2},{3},{4}`
(Lemma B-graph, kernel-checked witnesses `signWit`). Lemma B-sign then forces rows of a frame to have disjoint
supports, and Lemma B-blocks gives `|det X| = 16` or `|det X| ≥ 8`, so `det Λ ≥ 16/p` or `8/p`.
-/

open Matrix

namespace CrossPolytope

/-! ## Lemma B-graph: the witnesses -/

/-- `r/p` is a vector of `Γ_s` of norm `1`. -/
def okVec (s : Fin 39) (r : Fin 4 → ℤ) : Bool :=
  (List.finRange 4).all (fun k => (r ᵥ* stH s) k % (stP s : ℤ) == 0) &&
    decide (|r 0| + |r 1| + |r 2| + |r 3| = (stP s : ℤ))

/-- The witness pair for `(s, i, j)` is valid. -/
def witOK (s : Fin 39) (i j : Fin 4) : Bool :=
  okVec s (signWit s i j).1 && okVec s (signWit s i j).2 &&
    decide (0 < (signWit s i j).1 i * (signWit s i j).1 j) &&
    decide ((signWit s i j).2 i * (signWit s i j).2 j < 0)

/-- The strata of Table 5 whose sign graph has the component `{1, 2}`. -/
def pairedStrata : Finset (Fin 39) := {21, 23, 26}

/-- **Lemma B-graph** [Lean, kernel]: witnesses for every pair of indices in different components. -/
theorem witOK_all : ∀ s ∈ forcedStrata, ∀ ij : Fin 4 × Fin 4, ij.1 < ij.2 →
    ¬(s ∈ pairedStrata ∧ ij = (0, 1)) → witOK s ij.1 ij.2 = true := by
  decide +kernel

lemma okVec_sound {s : Fin 39} {r : Fin 4 → ℤ} (h : okVec s r = true) :
    ((stP s : ℝ)⁻¹ • toR r) ∈ stratumLat s ∧ l1 ((stP s : ℝ)⁻¹ • toR r) = 1 := by
  simp only [okVec, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const,
    decide_eq_true_eq] at h
  obtain ⟨hd, hn⟩ := h
  have hp : (0 : ℝ) < stP s := by exact_mod_cast (strata_cert s).1
  refine ⟨?_, ?_⟩
  · rw [stratumLat_eq]
    refine ⟨fun k => (r ᵥ* stH s) k / (stP s : ℤ), ?_⟩
    rw [smul_vecMul, ← toR_vecMul]
    funext k
    simp only [Pi.smul_apply, toR, smul_eq_mul]
    rw [Int.cast_div (Int.dvd_of_emod_eq_zero (hd k)) (by exact_mod_cast hp.ne'), div_eq_inv_mul]
    norm_cast
  · rw [l1_smul, abs_inv, abs_of_pos hp]
    have : l1 (toR r) = ((|r 0| + |r 1| + |r 2| + |r 3| : ℤ) : ℝ) := by simp [l1, toR, Fin.sum_univ_four]
    rw [this, hn]
    push_cast
    exact inv_mul_cancel₀ hp.ne'

/-- Lemma B-sign applied to the witnesses: rows `i` and `j` of a frame with frame lattice `Γ_s` have disjoint
supports. -/
theorem forced_disjoint {B X : Mat} {s : Fin 39} (hB : Admissible B) (hX : IsFrame B X)
    (he : frameLat B X = stratumLat s) {i j : Fin 4} (h : witOK s i j = true) (k : Fin 4) :
    X i k * X j k = 0 := by
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hpos⟩, hneg⟩ := h
  obtain ⟨hc, hc1⟩ := okVec_sound h1
  obtain ⟨hd, hd1⟩ := okVec_sound h2
  have hp : (0 : ℝ) < stP s := by exact_mod_cast (strata_cert s).1
  have hp2 : 0 < ((stP s : ℝ)⁻¹) ^ 2 := by positivity
  refine B_disjoint hB hX (he ▸ hc) hc1 (he ▸ hd) hd1 ?_ ?_ k
  · simp only [Pi.smul_apply, toR, smul_eq_mul]
    have : (0 : ℝ) < ((signWit s i j).1 i * (signWit s i j).1 j : ℤ) := by exact_mod_cast hpos
    push_cast at this
    nlinarith
  · simp only [Pi.smul_apply, toR, smul_eq_mul]
    have : (((signWit s i j).2 i * (signWit s i j).2 j : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
    push_cast at this
    nlinarith

/-! ## Lemma B-blocks -/

/-- The support of a row. -/
noncomputable def supp (x : V) : Finset (Fin 4) := Finset.univ.filter fun k => x k ≠ 0

lemma mem_supp {x : V} {k : Fin 4} : k ∈ supp x ↔ x k ≠ 0 := by simp [supp]

lemma supp_nonempty {x : V} (h : l1 x = 2) : (supp x).Nonempty := by
  by_contra h0
  rw [Finset.not_nonempty_iff_eq_empty] at h0
  have : ∀ k, x k = 0 := fun k => by
    by_contra hk; have := mem_supp.2 hk; rw [h0] at this; simp at this
  have : l1 x = 0 := by simp [l1, this]
  linarith

lemma supp_disjoint {x y : V} (h : ∀ k, x k * y k = 0) : Disjoint (supp x) (supp y) := by
  rw [Finset.disjoint_left]
  intro k hx hy
  exact mul_ne_zero (mem_supp.1 hx) (mem_supp.1 hy) (h k)

lemma sum_sq_of_supp {x : V} {a : Fin 4} (h : supp x = {a}) : ∑ k, x k ^ 2 = (l1 x) ^ 2 := by
  have z : ∀ k, k ≠ a → x k = 0 := fun k hk => by
    by_contra h0; have := mem_supp.2 h0; rw [h] at this; exact hk (Finset.mem_singleton.1 this)
  unfold l1
  rw [Finset.sum_eq_single a (fun k _ hk => by rw [z k hk]; ring) (by simp),
    Finset.sum_eq_single a (fun k _ hk => by rw [z k hk, abs_zero]) (by simp), sq_abs]

/-- The entries of the Gram matrix `X Xᵀ`. -/
lemma gram_apply (X : Mat) (i j : Fin 4) : (X * Xᵀ) i j = ∑ k, X i k * X j k := by
  simp [Matrix.mul_apply]

lemma det_sq_gram (X : Mat) : X.det ^ 2 = (X * Xᵀ).det := by
  rw [det_mul, det_transpose, sq]

/-- Lemma B-blocks, four singleton parts: rows with pairwise disjoint supports give `|det X| = 16`. -/
theorem blocks_four {B X : Mat} (hX : IsFrame B X) (hdis : ∀ i j : Fin 4, i ≠ j → ∀ k, X i k * X j k = 0) :
    |X.det| = 16 := by
  have hne := fun i => supp_nonempty (hX.2 i).2
  have hcard : ∑ i, (supp (X i)).card ≤ 4 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => supp_disjoint (hdis i j hij))]
    exact (Finset.card_le_univ _).trans (by simp)
  have h1 : ∀ i, (supp (X i)).card = 1 := by
    have p0 := (hne 0).card_pos; have p1 := (hne 1).card_pos
    have p2 := (hne 2).card_pos; have p3 := (hne 3).card_pos
    rw [Fin.sum_univ_four] at hcard
    intro i; fin_cases i <;> simp <;> omega
  have hg : X * Xᵀ = diagonal fun _ => 4 := by
    ext i j
    rw [gram_apply]
    by_cases hij : i = j
    · subst hij
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (h1 i)
      rw [diagonal_apply_eq, ← sq_sum_sq i ha]
    · rw [diagonal_apply_ne _ hij]
      exact Finset.sum_eq_zero fun k _ => hdis i j hij k
  have h256 : X.det ^ 2 = 256 := by
    rw [det_sq_gram, hg, det_diagonal]; norm_num
  have := abs_nonneg X.det
  nlinarith [sq_abs X.det]
where
  sq_sum_sq (i : Fin 4) {a : Fin 4} (ha : supp (X i) = {a}) : (4 : ℝ) = ∑ k, X i k * X i k := by
    have := sum_sq_of_supp ha
    rw [(hX.2 i).2] at this
    simp_rw [← sq]; rw [this]; norm_num

/-- The Gram determinant of two rows supported on two columns `a ≠ b`. -/
lemma gram_two {x y : V} {a b : Fin 4} (hab : a ≠ b) (hx : ∀ k, k ≠ a → k ≠ b → x k = 0)
    (hy : ∀ k, k ≠ a → k ≠ b → y k = 0) :
    (∑ k, x k * x k) * (∑ k, y k * y k) - (∑ k, x k * y k) ^ 2 = (x a * y b - x b * y a) ^ 2 := by
  have red : ∀ f : Fin 4 → ℝ, (∀ k, k ≠ a → k ≠ b → f k = 0) → ∑ k, f k = f a + f b := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun k _ hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hf k hk.1 hk.2),
      Finset.sum_pair hab]
  rw [red (fun k => x k * x k) (fun k h1 h2 => by simp [hx k h1 h2]),
    red (fun k => y k * y k) (fun k h1 h2 => by simp [hy k h1 h2]),
    red (fun k => x k * y k) (fun k h1 h2 => by simp [hx k h1 h2])]
  ring

lemma det_pattern (g00 g01 g11 : ℝ) :
    (!![g00, g01, 0, 0; g01, g11, 0, 0; 0, 0, 4, 0; 0, 0, 0, 4] : Mat).det = 16 * (g00 * g11 - g01 ^ 2) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have : (![0, 0, 0, 4] : Fin 4 → ℝ) (Fin.succAbove 1 2) = 4 := rfl
  rw [this]; ring

/-- Lemma B-blocks, parts `{1, 2}, {3}, {4}`: `|det X| ≥ 8`. -/
theorem blocks_three {B X : Mat} (hB : Admissible B) (hX : IsFrame B X)
    (hdis : ∀ i j : Fin 4, i ≠ j → (2 ≤ i ∨ 2 ≤ j) → ∀ k, X i k * X j k = 0) : 8 ≤ |X.det| := by
  set T := supp (X 0) ∪ supp (X 1)
  -- the Gram determinant of rows 0, 1 for two columns covering their supports
  have hG : ∀ a b : Fin 4, a ≠ b → T ⊆ {a, b} →
      (∑ k, X 0 k * X 0 k) * (∑ k, X 1 k * X 1 k) - (∑ k, X 0 k * X 1 k) ^ 2 =
        (X 0 a * X 1 b - X 0 b * X 1 a) ^ 2 := by
    intro a b hab hT
    have off : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ k, k ≠ a → k ≠ b → X i k = 0 := by
      intro i hi k h1 h2
      by_contra h0
      have hk : k ∈ T := by
        rcases hi with rfl | rfl
        · exact Finset.mem_union_left _ (mem_supp.2 h0)
        · exact Finset.mem_union_right _ (mem_supp.2 h0)
      have := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    exact gram_two hab (off 0 (Or.inl rfl)) (off 1 (Or.inr rfl))
  have hd : ∀ i j : Fin 4, i ≠ j → (2 ≤ i ∨ 2 ≤ j) → Disjoint (supp (X i)) (supp (X j)) :=
    fun i j h h' => supp_disjoint (hdis i j h h')
  have hS2 := supp_nonempty (hX.2 2).2
  have hS3 := supp_nonempty (hX.2 3).2
  have dT2 : Disjoint T (supp (X 2)) :=
    Finset.disjoint_union_left.2 ⟨hd 0 2 (by decide) (by decide), hd 1 2 (by decide) (by decide)⟩
  have dT3 : Disjoint T (supp (X 3)) :=
    Finset.disjoint_union_left.2 ⟨hd 0 3 (by decide) (by decide), hd 1 3 (by decide) (by decide)⟩
  have d23 : Disjoint (supp (X 2)) (supp (X 3)) := hd 2 3 (by decide) (by decide)
  have hsum : T.card + (supp (X 2)).card + (supp (X 3)).card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint dT2, ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨dT3, d23⟩)]
    exact (Finset.card_le_univ _).trans (by simp)
  -- the Gram matrix
  have hsq : ∀ i : Fin 4, 2 ≤ i → (supp (X i)).card = 1 → ∑ k, X i k * X i k = 4 := by
    intro i _ h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    have := sum_sq_of_supp ha
    rw [(hX.2 i).2] at this
    simp_rw [← sq]; rw [this]; norm_num
  have hgram : ∀ (c2 : (supp (X 2)).card = 1) (c3 : (supp (X 3)).card = 1), X * Xᵀ =
      !![∑ k, X 0 k * X 0 k, ∑ k, X 0 k * X 1 k, 0, 0; ∑ k, X 0 k * X 1 k, ∑ k, X 1 k * X 1 k, 0, 0;
        0, 0, 4, 0; 0, 0, 0, 4] := by
    intro c2 c3
    have z : ∀ i j : Fin 4, i ≠ j → (2 ≤ i ∨ 2 ≤ j) → ∑ k, X i k * X j k = 0 :=
      fun i j h h' => Finset.sum_eq_zero fun k _ => hdis i j h h' k
    ext i j
    rw [gram_apply]
    fin_cases i <;> fin_cases j <;> simp only [of_apply, cons_val', empty_val', cons_val_fin_one] <;>
      first
      | rfl
      | exact (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      | exact z _ _ (by decide) (by decide)
      | exact hsq _ (by decide) c2
      | exact hsq _ (by decide) c3
  -- `T` has at least two elements
  have hT2 : 2 ≤ T.card := by
    by_contra hlt
    push Not at hlt
    have hTne : T.Nonempty := (supp_nonempty (hX.2 0).2).mono Finset.subset_union_left
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by have := hTne.card_pos; omega : T.card = 1)
    -- rows 0 and 1 are multiples of `e_a`, hence dependent
    have hk0 : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ k, k ≠ a → X i k = 0 := by
      intro i hi k hk
      by_contra h0
      have hk' : k ∈ T := by
        rcases hi with rfl | rfl
        · exact Finset.mem_union_left _ (mem_supp.2 h0)
        · exact Finset.mem_union_right _ (mem_supp.2 h0)
      rw [ha] at hk'; exact hk (Finset.mem_singleton.1 hk')
    have hXa : X 0 a ≠ 0 := by
      obtain ⟨k, hk⟩ := supp_nonempty (hX.2 0).2
      by_cases e : k = a
      · rw [← e]; exact mem_supp.1 hk
      · exact absurd (hk0 0 (Or.inl rfl) k e) (mem_supp.1 hk)
    set c : V := ![X 1 a, -X 0 a, 0, 0]
    have hc0 : c ≠ 0 := fun h => hXa (by simpa [c] using congrFun h 1)
    apply vecMul_ne_zero hX.1 hc0
    funext k
    simp only [vecMul, dotProduct, Fin.sum_univ_four, c, Pi.zero_apply]
    by_cases e : k = a
    · subst e; simp; ring
    · rw [hk0 0 (Or.inl rfl) k e, hk0 1 (Or.inr rfl) k e]; simp
  have c2 : (supp (X 2)).card = 1 := by have := hS2.card_pos; have := hS3.card_pos; omega
  have c3 : (supp (X 3)).card = 1 := by have := hS2.card_pos; have := hS3.card_pos; omega
  obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.1 (by have := hS2.card_pos; have := hS3.card_pos; omega :
    T.card = 2)
  have hdet := det_sq_gram X
  rw [hgram c2 c3, det_pattern, hG a b hab hT.le] at hdet
  -- the 2×2 block and planar Minkowski
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![X 0 a, X 0 b; X 1 a, X 1 b]
  have hMdet : M.det = X 0 a * X 1 b - X 0 b * X 1 a := by simp [M, det_fin_two]
  have off : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ k, k ≠ a → k ≠ b → X i k = 0 := by
    intro i hi k h1 h2
    by_contra h0
    have hk : k ∈ T := by
      rcases hi with rfl | rfl
      · exact Finset.mem_union_left _ (mem_supp.2 h0)
      · exact Finset.mem_union_right _ (mem_supp.2 h0)
    rw [hT] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    tauto
  have hM0 : M.det ≠ 0 := by
    intro h0; apply hX.1; rw [hMdet] at h0; rw [h0] at hdet; simpa using hdet
  have hmink := planar_minkowski hM0 (r := 2) (by norm_num) (fun q hq => by
    obtain ⟨U, hU⟩ := exists_int_mul (B := X) (C := B) fun i => (hX.2 i).1
    set q4 : Fin 4 → ℤ := ![q 0, q 1, 0, 0]
    have hq4 : q4 ≠ 0 := by
      intro h; apply hq; funext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    have hv : toR q4 ᵥ* X = toR (q4 ᵥ* U) ᵥ* B := by rw [← hU, ← vecMul_vecMul, toR_vecMul]
    have h2 := hB.2 (q4 ᵥ* U) (fun h0 => vecMul_ne_zero hX.1 (fun h => hq4 (toR_injective h)) (by
      rw [hv, h0, toR_zero, zero_vecMul]))
    rw [← hv] at h2
    have hcol : ∀ k, (toR q4 ᵥ* X) k = q 0 * X 0 k + q 1 * X 1 k := by
      intro k; simp [vecMul, dotProduct, Fin.sum_univ_four, q4, toR]
    have hl : l1 (toR q4 ᵥ* X) = |(toR q4 ᵥ* X) a| + |(toR q4 ᵥ* X) b| := by
      unfold l1
      rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hcol, off 0 (Or.inl rfl) k hk.1 hk.2, off 1 (Or.inr rfl) k hk.1 hk.2]; simp),
        Finset.sum_pair hab]
    rw [hl, hcol, hcol] at h2
    simpa [M, vecMul, dotProduct, Fin.sum_univ_two] using h2)
  rw [hMdet] at hmink
  have h64 : 64 ≤ X.det ^ 2 := by rw [hdet]; nlinarith [sq_abs (X 0 a * X 1 b - X 0 b * X 1 a)]
  nlinarith [sq_abs X.det, abs_nonneg X.det]

/-! ## Proposition B-forced -/

theorem forcedBound_eq : ∀ s ∈ forcedStrata,
    forcedBound s = (if s ∈ pairedStrata then 8 else 16) / (stP s : ℚ) := by
  intro s hs
  simp only [forcedStrata, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [forcedBound, pairedStrata, stP] <;> norm_num

/-- **Proposition B-forced** [Lean]. -/
theorem prop_B_forced {B X : Mat} {s : Fin 39} (hs : s ∈ forcedStrata) (hB : Admissible B)
    (hX : IsFrame B X) (hst : InStratum B X s) : (forcedBound s : ℝ) ≤ |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hdetY := abs_det_frame hB.1 hY he
  have hp : (0 : ℝ) < stP s := by exact_mod_cast (strata_cert s).1
  have dis : ∀ i j : Fin 4, i ≠ j → ¬(s ∈ pairedStrata ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) →
      ∀ k, Y i k * Y j k = 0 := by
    intro i j hij hn k
    rcases lt_or_gt_of_ne hij with h | h
    · exact forced_disjoint hB hY he (witOK_all s hs (i, j) h (by
        rintro ⟨h1, h2⟩; exact hn ⟨h1, Or.inl (Prod.mk.inj h2)⟩)) k
    · rw [mul_comm]
      exact forced_disjoint hB hY he (witOK_all s hs (j, i) h (by
        rintro ⟨h1, h2⟩; exact hn ⟨h1, Or.inr (Prod.mk.inj h2).symm⟩)) k
  have hb := forcedBound_eq s hs
  have key : (forcedBound s : ℝ) * stP s ≤ |Y.det| := by
    rw [hb]
    split_ifs with hps
    · push_cast
      rw [div_mul_cancel₀ _ hp.ne']
      refine blocks_three hB hY fun i j hij h2 k => dis i j hij ?_ k
      rintro ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> simp at h2
    · push_cast
      rw [div_mul_cancel₀ _ hp.ne']
      exact (blocks_four hY fun i j hij k => dis i j hij (fun h => hps h.1) k).ge
  rw [hdetY] at key
  nlinarith

end CrossPolytope

import CrossPolytope.D2Glue

/-!
# Stratum 17 is excluded (paper v1n §5.6, Proposition D2-masses for `s = 17`)

`Γ₁₇ = ℤ⁴ + ℤ(½, 0, ½, ½) + ℤ(0, ⅓, ⅓, ⅓)`, `p = 6`. Lemma B-sign for `(0, ⅓, ⅓, ⅓)` makes the rows
`2, 3, 4` nonnegative after column signs; negating `X₁` leaves at most two negative entries, which a column
permutation moves to the first columns. So the sign pattern is one of `𝓔₁₇` (masks `0, 1, 3`), and Lemma
D2-comp17 (the run fact `fact17`) with Lemma D2-tree (`search_sound`) gives `|det X| > 243/50`.
-/

open Matrix MassBox MassData

namespace CrossPolytope

/-- Membership of the tests in `6Γ₁₇`, of `(0, ⅓, ⅓, ⅓)`, the closure of the tests under negating the
first coordinate, their norms and lengths, and the initial box. -/
theorem s17_data : stP 17 = 6 ∧ (tests17.all fun c => memOK 17 (toV c) && decide (toV c ≠ 0)) = true ∧
    memOK 17 ![0, 2, 2, 2] = true ∧ closedRow tests17 1 ![-1, 1, 1, 1] = true ∧
    (tests17.all fun c => decide (c.length = 4) &&
      decide (|c.getD 0 0| + |c.getD 1 0| + |c.getD 2 0| + |c.getD 3 0| ≤ 12)) = true ∧
    initOK [15, 15, 15, 15] = true := by
  decide +kernel

/-- The negative columns of the first row. -/
noncomputable def negs (Y : Mat) : Fin 4 → Bool := fun k => decide (Y 0 k < 0)

theorem sort_negs : ∀ u : Fin 4 → Bool, cnt u ≤ 2 → ∃ σ : Equiv.Perm (Fin 4),
    mask (u ∘ σ) ∈ ([0, 1, 3] : List ℕ) ∧ ∀ j : Fin 4, (mask (u ∘ σ)).testBit j = u (σ j) := by
  decide

/-- **Lemma (stratum 17 normal form)**: the frame conditions give a frame with the same `|det|` whose sign
pattern is one of `𝓔₁₇`. -/
theorem reduce17 {Y : Mat} (hG : GoodT tests17 6 Y)
    (hs : ∀ k (i j : Fin 4), i ≠ 0 → j ≠ 0 → 0 ≤ Y i k * Y j k) :
    ∃ Y' : Mat, ∃ m ∈ ([0, 1, 3] : List ℕ), GoodT tests17 6 Y' ∧ |Y'.det| = |Y.det| ∧
      SignOK [m, 0, 0, 0] Y' := by
  -- step 1: column signs
  set e : Fin 4 → ℝ := fun k => if Y 1 k < 0 ∨ Y 2 k < 0 ∨ Y 3 k < 0 then -1 else 1
  have he : ∀ k, |e k| = 1 := fun k => by simp only [e]; split_ifs <;> simp
  set Y1 := colMove 1 e Y
  have h1 : GoodT tests17 6 Y1 := colMove_good hG 1 he
  have d1 : |Y1.det| = |Y.det| := colMove_det 1 he Y
  have p1 : ∀ i : Fin 4, i ≠ 0 → ∀ k, 0 ≤ Y1 i k := by
    intro i hi k
    simp only [Y1, colMove, Equiv.Perm.coe_one, id, e]
    split_ifs with hn
    · rcases hn with hn | hn | hn
      · have := hs k i 1 hi (by decide); nlinarith
      · have := hs k i 2 hi (by decide); nlinarith
      · have := hs k i 3 hi (by decide); nlinarith
    · push_neg at hn
      fin_cases i
      · exact absurd rfl hi
      all_goals simp only [one_mul]; first | exact hn.1 | exact hn.2.1 | exact hn.2.2
  -- step 2: at most two negative entries in row 1
  have step2 : ∃ Y2 : Mat, GoodT tests17 6 Y2 ∧ |Y2.det| = |Y.det| ∧ (∀ i : Fin 4, i ≠ 0 → ∀ k, 0 ≤ Y2 i k) ∧
      cnt (negs Y2) ≤ 2 := by
    by_cases hc : 3 ≤ cnt (negs Y1)
    · have hg : ∀ r, |((![-1, 1, 1, 1] : Fin 4 → ℤ) r : ℝ)| = 1 := fun r => by fin_cases r <;> simp
      refine ⟨rowMove 1 ![-1, 1, 1, 1] Y1, rowMove_good h1 hg s17_data.2.2.2.1, by rw [rowMove_det 1 hg, d1],
        fun i hi k => ?_, cnt_flip _ _ (fun k hk => ?_) hc⟩
      · have := p1 i hi k
        fin_cases i
        · exact absurd rfl hi
        all_goals simpa [rowMove] using this
      · simp only [negs, rowMove, decide_eq_true_eq, decide_eq_false_iff_not] at hk ⊢
        simp at hk; linarith
    · exact ⟨Y1, h1, d1, p1, by omega⟩
  obtain ⟨Y2, h2, d2, p2, c2⟩ := step2
  -- step 3: move the negative entries to the first columns
  obtain ⟨σ, hm, hb⟩ := sort_negs (negs Y2) c2
  have he1 : ∀ k : Fin 4, |(fun _ => (1 : ℝ)) k| = 1 := fun k => by simp
  refine ⟨colMove σ (fun _ => 1) Y2, mask (negs Y2 ∘ σ), hm, colMove_good h2 σ he1, by
    rw [colMove_det σ he1, d2], fun r j => ?_⟩
  simp only [colMove, one_mul]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, List.getD_cons_zero]
    rw [hb j]
    simp only [negs, Function.comp]
    by_cases hn : Y2 0 (σ j) < 0
    · simp [hn, hn.le]
    · simp [hn, not_lt.mp hn]
  all_goals simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, List.getD_cons_succ, List.getD_cons_zero,
    Nat.zero_testBit, Bool.false_eq_true, if_false]
  all_goals first | exact p2 1 (by decide) _ | exact p2 2 (by decide) _ | exact p2 3 (by decide) _

/-- A frame with frame lattice `Γ₁₇` and the run fact give `|det Y| > 243/50`. -/
theorem s17_det {B Y : Mat} (hB : Admissible B) (hY : IsFrame B Y) (he : frameLat B Y = stratumLat 17)
    (hrun : fact17 = true) : 6 * (81 / 100) < |Y.det| := by
  obtain ⟨hp, hT, hb, -, hN, hI⟩ := s17_data
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT hN
  have hG : GoodT tests17 6 Y := ⟨fun r => (hY.2 r).2, fun c hc => by
    have := passes_of_frame hB hY he (hT c hc).1 (hT c hc).2; rwa [hp] at this⟩
  have hs : ∀ k (i j : Fin 4), i ≠ 0 → j ≠ 0 → 0 ≤ Y i k * Y j k := by
    intro k i j hi hj
    have hc : (stP 17 : ℝ)⁻¹ • toR ![0, 2, 2, 2] ∈ frameLat B Y := by rw [he]; exact memOK_sound hb
    have h1 : l1 ((stP 17 : ℝ)⁻¹ • toR ![0, 2, 2, 2]) = 1 := by
      rw [hp]; simp [l1, Fin.sum_univ_four, toR]; norm_num
    have := B_sign hB hY hc h1 i j k
    have ci : ∀ i : Fin 4, i ≠ 0 → ((stP 17 : ℝ)⁻¹ • toR ![0, 2, 2, 2]) i = 1 / 3 := by
      intro i hi; rw [hp]; fin_cases i <;> simp_all [toR] <;> norm_num
    rw [ci i hi, ci j hj, show (1 / 3 * Y i k) * (1 / 3 * Y j k) = (1 / 9) * (Y i k * Y j k) by ring] at this
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1 / 9) (not_le.mp hneg)
    linarith
  obtain ⟨Y', m, hm, hG', hd, hS⟩ := reduce17 hG hs
  rw [← hd]
  simp only [fact17, List.all_eq_true] at hrun
  have hv := hrun m hm
  have hm16 : m < 16 := by simp at hm; omega
  have hsupp : SuppOK [15, 15, 15, 15] Y' := by
    intro r j hj; exfalso; revert hj; revert r j; decide
  have e6 : ((prob17 81 m).1.idx : ℝ) = 6 := by simp [prob17, mkProb]
  have key := search_sound (P := (prob17 81 m).1) (tests := tests17) (X := Y') (l := (prob17 81 m).2)
    (f := 1000) (n := 0) hG'.1 hS hsupp
    (fun r hr => by simp only [prob17, mkProb]; interval_cases r <;> simp)
    (fun r hr => by simp only [prob17, mkProb]; interval_cases r <;> simp [hm16])
    (fun c hc => by
      have := (hN c hc).2
      simp only [prob17, mkProb, Fin.sum_univ_four]
      have e : ∀ x : ℤ, |(x : ℝ)| = ((|x| : ℤ) : ℝ) := fun x => (Int.cast_abs).symm
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, e]
      exact_mod_cast this)
    rfl (fun c hc => (hN c hc).1)
    (fun c hc => by have := hG'.2 c hc; rw [e6]; unfold tv toV at this; linarith)
    (inv_initBox hI hG'.1 hsupp) hv
  simp only [prob17, mkProb] at key
  push_cast at key
  linarith

/-- **Proposition D2-masses, stratum 17** [Lean, from the run fact `fact17`]. -/
theorem prop_D2_s17 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (hst : InStratum B X 17)
    (hrun : fact17 = true) : 81 / 100 < |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hd := abs_det_frame hB.1 hY he
  have := s17_det hB hY he hrun
  rw [hd, s17_data.1] at this
  push_cast at this
  linarith

end CrossPolytope

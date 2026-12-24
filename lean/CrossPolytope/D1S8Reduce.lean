import CrossPolytope.D1S8Defs

/-!
# Stratum 8: the reduction to the 112 cases (paper v1n, Lemma D1-cases8)

`Pre8 Y` collects what is used of a frame `Y` in stratum 8: the rows have norm `2`, the test vectors
give `‖cY‖₁ ≥ 4`, and rows `1, 2` and rows `3, 4` have disjoint supports (Lemma B-sign).  Signed
column permutations, the swap of rows `1, 2` and the negation of row `3` or `4` keep `Pre8` and
`|det Y|`; with them `Y` gets the sign pattern of a case whose code passes `CodeOK`.
-/

open Matrix

namespace BoxSearch

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def Pre8 (Y : M4) : Prop := Good8 Y ∧ ∀ k, Y 0 k * Y 1 k = 0 ∧ Y 2 k * Y 3 k = 0

/-! ## Codes -/

def firstT (u : Fin 4 → Bool) : Fin 4 := if u 0 then 0 else if u 1 then 1 else if u 2 then 2 else 3
def firstF (u : Fin 4 → Bool) : Fin 4 := firstT fun k => !u k

/-- The normal form of a case: `A₂` is neither empty nor everything, and the signs at `min A₂` and at
`min (A₂)ᶜ` are `+`. -/
def CodeOK (c : Code) : Bool :=
  (c.u0 || c.u1 || c.u2 || c.u3) && !(c.u0 && c.u1 && c.u2 && c.u3) && c.t (firstT c.u) &&
    c.t (firstF c.u)

theorem firstT_spec : ∀ u0 u1 u2 u3 : Bool, (u0 || u1 || u2 || u3) = true →
    (![u0, u1, u2, u3] : Fin 4 → Bool) (firstT ![u0, u1, u2, u3]) = true := by decide

theorem firstF_spec : ∀ u0 u1 u2 u3 : Bool, (!(u0 && u1 && u2 && u3)) = true →
    (![u0, u1, u2, u3] : Fin 4 → Bool) (firstF ![u0, u1, u2, u3]) = false := by decide

lemma fun4 (u : Fin 4 → Bool) : u = ![u 0, u 1, u 2, u 3] := by
  funext k; fin_cases k <;> rfl

/-! ## The moves -/

def swp (c : Fin 4 → ℤ) : Fin 4 → ℤ := fun r => c (Equiv.swap 0 1 r)
def negAt (i : Fin 4) (c : Fin 4 → ℤ) : Fin 4 → ℤ := fun r => if r = i then -c r else c r

/-- The test vectors are closed, up to sign, under a map. -/
def closedB (f : (Fin 4 → ℤ) → (Fin 4 → ℤ)) : Bool :=
  C8.all fun c => (C8.map l4).contains (l4 (f c)) || (C8.map l4).contains (l4 (-(f c)))

theorem closed8 : closedB swp = true ∧ closedB (negAt 2) = true ∧ closedB (negAt 3) = true := by
  decide +kernel

lemma l4_inj {c d : Fin 4 → ℤ} (h : l4 c = l4 d) : c = d := by
  simp only [l4, List.cons.injEq] at h
  funext k; fin_cases k
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1]

lemma closedB_sound {f : (Fin 4 → ℤ) → (Fin 4 → ℤ)} (h : closedB f = true) {c : Fin 4 → ℤ} (hc : c ∈ C8) :
    ∃ d ∈ C8, f c = d ∨ f c = -d := by
  simp only [closedB, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at h
  rcases h c hc with ⟨d, hd, e⟩ | ⟨d, hd, e⟩
  · exact ⟨d, hd, Or.inl (l4_inj e).symm⟩
  · exact ⟨d, hd, Or.inr (by rw [l4_inj e, neg_neg])⟩

lemma good_of {Y Y' : M4} (hG : Good8 Y) (h1 : ∀ r, ∑ k, |Y' r k| = 2)
    (h3 : ∀ c ∈ C8, ∃ d ∈ C8, ∑ k, |∑ r, (c r : ℝ) * Y' r k| = ∑ k, |∑ r, (d r : ℝ) * Y r k|) : Good8 Y' :=
  ⟨h1, fun c hc => by obtain ⟨d, hd, e⟩ := h3 c hc; rw [e]; exact hG.2 d hd⟩

lemma abs_sum_neg (d : Fin 4 → ℤ) (Y : M4) (k : Fin 4) :
    |∑ r, ((-d) r : ℝ) * Y r k| = |∑ r, (d r : ℝ) * Y r k| := by
  rw [← abs_neg, ← Finset.sum_neg_distrib]; congr 1; congr 1; ext r
  simp only [Pi.neg_apply, Int.cast_neg]; ring

/-- Swap rows `1, 2`. -/
lemma pre_swap {Y : M4} (h : Pre8 Y) : Pre8 (Y.submatrix (Equiv.swap 0 1) id) ∧
    |(Y.submatrix (Equiv.swap 0 1) id).det| = |Y.det| := by
  refine ⟨⟨good_of h.1 (fun r => h.1.1 _) fun c hc => ?_, fun k => ?_⟩, ?_⟩
  · obtain ⟨d, hd, e⟩ := closedB_sound closed8.1 hc
    refine ⟨d, hd, Finset.sum_congr rfl fun k _ => ?_⟩
    have : ∑ r, (c r : ℝ) * Y (Equiv.swap 0 1 r) k = ∑ r, ((swp c) r : ℝ) * Y r k := by
      rw [← Equiv.sum_comp (Equiv.swap 0 1) (fun r => ((swp c) r : ℝ) * Y r k)]
      simp [swp]
    simp only [submatrix_apply, id]
    rw [this]
    rcases e with e | e <;> rw [e]
    exact abs_sum_neg d Y k
  · have := h.2 k
    simp only [submatrix_apply, id, Equiv.swap_apply_left, Equiv.swap_apply_right]
    refine ⟨by rw [mul_comm]; exact this.1, ?_⟩
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact this.2
  · rw [det_permute, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1)) with e | e <;> simp [e]

/-- Negate row `i ∈ {3, 4}`. -/
def negRow (i : Fin 4) (Y : M4) : M4 := fun r k => if r = i then -Y r k else Y r k

lemma pre_neg {Y : M4} (h : Pre8 Y) {i : Fin 4} (hi : i = 2 ∨ i = 3) : Pre8 (negRow i Y) ∧
    |(negRow i Y).det| = |Y.det| := by
  have hab : ∀ r k, |negRow i Y r k| = |Y r k| := fun r k => by
    unfold negRow; split_ifs <;> simp
  refine ⟨⟨good_of h.1 (fun r => by simp_rw [hab]; exact h.1.1 r) fun c hc => ?_, fun k => ?_⟩, ?_⟩
  · obtain ⟨d, hd, e⟩ := closedB_sound (show closedB (negAt i) = true by
      rcases hi with rfl | rfl; exacts [closed8.2.1, closed8.2.2]) hc
    refine ⟨d, hd, Finset.sum_congr rfl fun k _ => ?_⟩
    have : ∑ r, (c r : ℝ) * negRow i Y r k = ∑ r, ((negAt i c) r : ℝ) * Y r k := by
      congr 1; ext r; unfold negRow negAt; split_ifs <;> push_cast <;> ring
    rw [this]
    rcases e with e | e <;> rw [e]
    exact abs_sum_neg d Y k
  · have := h.2 k
    unfold negRow
    rcases hi with rfl | rfl <;> simp only [show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide,
      show (2 : Fin 4) ≠ 3 by decide, if_true, if_false] <;>
      exact ⟨this.1, by linarith [this.2]⟩
  · have e : negRow i Y = Y.updateRow i ((-1 : ℝ) • Y i) := by
      ext r k; unfold negRow; by_cases hr : r = i
      · subst hr; simp
      · simp [hr]
    rw [e, det_updateRow_smul, updateRow_eq_self]; simp

/-- Permute the columns. -/
lemma pre_perm {Y : M4} (h : Pre8 Y) (σ : Equiv.Perm (Fin 4)) : Pre8 (Y.submatrix id σ) ∧
    |(Y.submatrix id σ).det| = |Y.det| := by
  refine ⟨⟨good_of h.1 (fun r => ?_) fun c hc => ⟨c, hc, ?_⟩, fun k => h.2 (σ k)⟩, ?_⟩
  · simp only [submatrix_apply, id]
    rw [Equiv.sum_comp σ (fun k => |Y r k|)]; exact h.1.1 r
  · simp only [submatrix_apply, id]
    exact Equiv.sum_comp σ (fun k => |∑ r, (c r : ℝ) * Y r k|)
  · rw [det_permute', abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

/-- Flip column signs so that rows `1, 2` become nonnegative. -/
noncomputable def eps01 (Y : M4) (k : Fin 4) : ℝ := if Y 0 k + Y 1 k < 0 then -1 else 1

lemma abs_eps01 (Y : M4) (k : Fin 4) : |eps01 Y k| = 1 := by unfold eps01; split_ifs <;> simp

lemma pre_sign {Y : M4} (h : Pre8 Y) : Pre8 (Y * diagonal (eps01 Y)) ∧
    |(Y * diagonal (eps01 Y)).det| = |Y.det| ∧
    ∀ k, 0 ≤ (Y * diagonal (eps01 Y)) 0 k ∧ 0 ≤ (Y * diagonal (eps01 Y)) 1 k := by
  have hW : ∀ r k, (Y * diagonal (eps01 Y)) r k = Y r k * eps01 Y k := fun r k => mul_diagonal _ _ _ _
  have hab : ∀ r k, |(Y * diagonal (eps01 Y)) r k| = |Y r k| := fun r k => by
    rw [hW, abs_mul, abs_eps01, mul_one]
  refine ⟨⟨good_of h.1 (fun r => by simp_rw [hab]; exact h.1.1 r) fun c hc =>
    ⟨c, hc, Finset.sum_congr rfl fun k _ => ?_⟩, fun k => ?_⟩, ?_, fun k => ?_⟩
  · simp_rw [hW]
    rw [show ∑ r, (c r : ℝ) * (Y r k * eps01 Y k) = (∑ r, (c r : ℝ) * Y r k) * eps01 Y k by
      rw [Finset.sum_mul]; congr 1; ext r; ring, abs_mul, abs_eps01, mul_one]
  · simp only [hW]
    obtain ⟨h1, h2⟩ := h.2 k
    exact ⟨by linear_combination eps01 Y k * eps01 Y k * h1, by linear_combination eps01 Y k * eps01 Y k * h2⟩
  · rw [det_mul, det_diagonal, abs_mul, Finset.abs_prod]; simp [abs_eps01]
  · simp only [hW]
    have h01 := (h.2 k).1
    unfold eps01
    rcases mul_eq_zero.1 h01 with h0 | h1
    · rw [h0]; split_ifs with hn <;> constructor <;> nlinarith
    · rw [h1]; split_ifs with hn <;> constructor <;> nlinarith

/-! ## The normal form -/

/-- The rows `1, 2` of a case with `A = inA a`. -/
def RowsA (Y : M4) (a : Bool) : Prop :=
  ∀ k, (inA a k = true → Y 1 k = 0 ∧ 0 ≤ Y 0 k) ∧ (inA a k = false → Y 0 k = 0 ∧ 0 ≤ Y 1 k)

lemma row_ne {Y : M4} (h : Pre8 Y) (r : Fin 4) : ∃ k, Y r k ≠ 0 := by
  by_contra hc; push_neg at hc
  have := h.1.1 r; simp [hc] at this

theorem exists_perm2 : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by decide

theorem fourth : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ∃ m : Fin 4, ∀ k : Fin 4, k = a ∨ k = b ∨ k = c ∨ k = m := by
  decide

/-- Row `1` lives on at most two columns, after a swap of rows `1, 2`. -/
lemma stepA1 {Y : M4} (h : Pre8 Y) : ∃ Y' : M4, Pre8 Y' ∧ |Y'.det| = |Y.det| ∧
    ∃ i j, ∀ k, k ≠ i → k ≠ j → Y' 0 k = 0 := by
  by_cases hc : ∃ i j, ∀ k, k ≠ i → k ≠ j → Y 0 k = 0
  · exact ⟨Y, h, rfl, hc⟩
  push_neg at hc
  obtain ⟨k1, a1, b1, c1⟩ := hc 0 1
  obtain ⟨k2, a2, b2, c2⟩ := hc k1 0
  obtain ⟨k3, a3, b3, c3⟩ := hc k1 k2
  obtain ⟨m, hm⟩ := fourth k1 k2 k3 a2.symm a3.symm b3.symm
  obtain ⟨hP, hd⟩ := pre_swap h
  refine ⟨_, hP, hd, m, m, fun k hk _ => ?_⟩
  simp only [submatrix_apply, id, Equiv.swap_apply_left]
  have z : ∀ q, Y 0 q ≠ 0 → Y 1 q = 0 := fun q hq => (mul_eq_zero.1 (h.2 q).1).resolve_left hq
  by_cases e1 : k = k1; · rw [e1]; exact z _ c1
  by_cases e2 : k = k2; · rw [e2]; exact z _ c2
  by_cases e3 : k = k3; · rw [e3]; exact z _ c3
  rcases hm k with e | e | e | e
  exacts [absurd e e1, absurd e e2, absurd e e3, absurd e hk]

/-- Rows `1, 2` in the form of a case, after a signed column permutation. -/
lemma stepA {Y : M4} (h : Pre8 Y) : ∃ Y' : M4, Pre8 Y' ∧ |Y'.det| = |Y.det| ∧ ∃ a, RowsA Y' a := by
  obtain ⟨Y1, h1, hd1, i, j, hij⟩ := stepA1 h
  have z : ∀ q, Y1 0 q ≠ 0 → Y1 1 q = 0 := fun q hq => (mul_eq_zero.1 (h1.2 q).1).resolve_left hq
  -- a single column `m` carries row 1
  have single : ∀ m, (∀ k, k ≠ m → Y1 0 k = 0) →
      ∃ Y' : M4, Pre8 Y' ∧ |Y'.det| = |Y.det| ∧ ∃ a, RowsA Y' a := by
    intro m hm
    have hm0 : Y1 0 m ≠ 0 := by
      obtain ⟨k, hk⟩ := row_ne h1 0
      by_contra hc; exact hk (by by_cases e : k = m; · rw [e]; exact hc
                                 exact hm k e)
    obtain ⟨h2, hd2⟩ := pre_perm h1 (Equiv.swap 0 m)
    obtain ⟨h3, hd3, hnn⟩ := pre_sign h2
    refine ⟨_, h3, by rw [hd3, hd2, hd1], false, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · have hk0 : k = 0 := by revert hk; fin_cases k <;> decide
      subst hk0
      refine ⟨?_, (hnn 0).1⟩
      rw [mul_diagonal]; simp only [submatrix_apply, id, Equiv.swap_apply_left]
      rw [z m hm0, zero_mul]
    · have hk0 : k ≠ 0 := by revert hk; fin_cases k <;> decide
      refine ⟨?_, (hnn k).2⟩
      rw [mul_diagonal]; simp only [submatrix_apply, id]
      rw [hm _ (fun e => hk0 ((Equiv.swap 0 m).injective (e.trans (Equiv.swap_apply_left 0 m).symm))),
        zero_mul]
  by_cases hi : Y1 0 i = 0
  · exact single j fun k hk => by by_cases e : k = i; · rw [e]; exact hi
                                  exact hij k e hk
  by_cases hj : Y1 0 j = 0
  · exact single i fun k hk => by by_cases e : k = j; · rw [e]; exact hj
                                  exact hij k hk e
  by_cases hij' : i = j
  · subst hij'; exact single i fun k hk => hij k hk hk
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm2 i j hij'
  obtain ⟨h2, hd2⟩ := pre_perm h1 σ
  obtain ⟨h3, hd3, hnn⟩ := pre_sign h2
  refine ⟨_, h3, by rw [hd3, hd2, hd1], true, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · refine ⟨?_, (hnn k).1⟩
    rw [mul_diagonal]; simp only [submatrix_apply, id]
    have : k = 0 ∨ k = 1 := by revert hk; fin_cases k <;> decide
    rcases this with rfl | rfl
    · rw [hσ0, z i hi, zero_mul]
    · rw [hσ1, z j hj, zero_mul]
  · refine ⟨?_, (hnn k).2⟩
    rw [mul_diagonal]; simp only [submatrix_apply, id]
    have h0 : k ≠ 0 := by revert hk; fin_cases k <;> decide
    have h1' : k ≠ 1 := by revert hk; fin_cases k <;> decide
    rw [hij _ (fun e => h0 (σ.injective (e.trans hσ0.symm))) (fun e => h1' (σ.injective (e.trans hσ1.symm))),
      zero_mul]

lemma fixRow {Y : M4} (h : Pre8 Y) {i : Fin 4} (hi : i = 2 ∨ i = 3) (k : Fin 4) :
    ∃ Y' : M4, Pre8 Y' ∧ |Y'.det| = |Y.det| ∧ (∀ r q, r ≠ i → Y' r q = Y r q) ∧
      (∀ q, Y' i q = Y i q ∨ Y' i q = -Y i q) ∧ 0 ≤ Y' i k := by
  by_cases hk : Y i k < 0
  · obtain ⟨h2, hd⟩ := pre_neg h hi
    exact ⟨_, h2, hd, fun r q hr => by simp [negRow, hr], fun q => Or.inr (by simp [negRow]),
      by simp [negRow]; linarith⟩
  · exact ⟨Y, h, rfl, fun _ _ _ => rfl, fun _ => Or.inl rfl, by linarith⟩

/-- The pattern of row 3 (as a Boolean vector). -/
noncomputable def uOf (Y : M4) : Fin 4 → Bool := fun k => decide (Y 2 k ≠ 0)

lemma u_or (Y : M4) : uOf Y = ![uOf Y 0, uOf Y 1, uOf Y 2, uOf Y 3] := fun4 _

lemma uOf_some {Y : M4} (h : Pre8 Y) : (uOf Y 0 || uOf Y 1 || uOf Y 2 || uOf Y 3) = true := by
  obtain ⟨k, hk⟩ := row_ne h 2
  have : uOf Y k = true := by simp [uOf, hk]
  fin_cases k <;> simp_all

lemma uOf_notall {Y : M4} (h : Pre8 Y) : (!(uOf Y 0 && uOf Y 1 && uOf Y 2 && uOf Y 3)) = true := by
  obtain ⟨k, hk⟩ := row_ne h 3
  have : uOf Y k = false := by
    have := (h.2 k).2; simp only [uOf, decide_eq_false_iff_not, not_not]
    exact (mul_eq_zero.1 this).resolve_right hk
  fin_cases k <;> simp_all

/-- Rows `3, 4`: the signs at `min A₂` and at `min (A₂)ᶜ` become `+`. -/
lemma stepB {Y : M4} (h : Pre8 Y) {a : Bool} (hA : RowsA Y a) : ∃ Y' : M4, Pre8 Y' ∧ |Y'.det| = |Y.det| ∧
    RowsA Y' a ∧ 0 < Y' 2 (firstT (uOf Y')) ∧ 0 ≤ Y' 3 (firstF (uOf Y')) := by
  obtain ⟨Y2, h2, hd2, hr2, hs2, hp2⟩ := fixRow h (Or.inl rfl) (firstT (uOf Y))
  have hu2 : uOf Y2 = uOf Y := by
    funext q; simp only [uOf]; rcases hs2 q with e | e <;> rw [e]; simp
  obtain ⟨Y3, h3, hd3, hr3, hs3, hp3⟩ := fixRow h2 (Or.inr rfl) (firstF (uOf Y2))
  have hu3 : uOf Y3 = uOf Y2 := by funext q; simp only [uOf]; rw [hr3 2 q (by decide)]
  refine ⟨Y3, h3, by rw [hd3, hd2], fun k => ?_, ?_, ?_⟩
  · rw [hr3 0 k (by decide), hr3 1 k (by decide), hr2 0 k (by decide), hr2 1 k (by decide)]; exact hA k
  · rw [hu3, hu2, hr3 2 _ (by decide)]
    have hne : Y 2 (firstT (uOf Y)) ≠ 0 := by
      have := firstT_spec _ _ _ _ (uOf_some h)
      rw [← u_or] at this; simpa [uOf] using this
    rcases hs2 (firstT (uOf Y)) with e | e
    · exact lt_of_le_of_ne hp2 (by rw [e]; exact hne.symm)
    · exact lt_of_le_of_ne hp2 (by rw [e]; exact (neg_ne_zero.2 hne).symm)
  · rw [hu3]; exact hp3

/-- The code of a normalised frame. -/
noncomputable def codeOf (Y : M4) (a : Bool) : Code :=
  let t : Fin 4 → Bool := fun k => if uOf Y k then decide (0 < Y 2 k) else decide (0 ≤ Y 3 k)
  ⟨a, uOf Y 0, uOf Y 1, uOf Y 2, uOf Y 3, t 0, t 1, t 2, t 3⟩

lemma codeOf_u (Y : M4) (a : Bool) : (codeOf Y a).u = uOf Y := by
  funext k; fin_cases k <;> rfl

lemma codeOf_t (Y : M4) (a : Bool) (k : Fin 4) :
    (codeOf Y a).t k = if uOf Y k then decide (0 < Y 2 k) else decide (0 ≤ Y 3 k) := by
  fin_cases k <;> rfl

theorem code_of {Y : M4} (h : Pre8 Y) {a : Bool} (hA : RowsA Y a) (h2 : 0 < Y 2 (firstT (uOf Y)))
    (h3 : 0 ≤ Y 3 (firstF (uOf Y))) : CodeOK (codeOf Y a) = true ∧ Matches (sgOf (codeOf Y a)) Y := by
  have hz : ∀ q, Y 2 q ≠ 0 → Y 3 q = 0 := fun q hq => (mul_eq_zero.1 (h.2 q).2).resolve_left hq
  refine ⟨?_, ?_⟩
  · have hT := firstT_spec _ _ _ _ (uOf_some h)
    have hF := firstF_spec _ _ _ _ (uOf_notall h)
    rw [← u_or] at hT hF
    simp only [CodeOK, Bool.and_eq_true]
    refine ⟨⟨⟨uOf_some h, uOf_notall h⟩, ?_⟩, ?_⟩
    · rw [codeOf_u, codeOf_t, hT]; simpa using h2
    · rw [codeOf_u, codeOf_t, hF]; simpa using h3
  have hu := codeOf_u Y a
  have ha : (codeOf Y a).a = a := rfl
  have hsg : ∀ k, sgOf (codeOf Y a) 0 k = (if inA a k then 1 else 0) ∧
      sgOf (codeOf Y a) 1 k = (if inA a k then 0 else 1) ∧
      sgOf (codeOf Y a) 2 k = (if uOf Y k then bsg (if uOf Y k then decide (0 < Y 2 k) else
        decide (0 ≤ Y 3 k)) else 0) ∧
      sgOf (codeOf Y a) 3 k = (if uOf Y k then 0 else bsg (if uOf Y k then decide (0 < Y 2 k) else
        decide (0 ≤ Y 3 k))) := fun k => by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [sgOf, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, hu, codeOf_t]
  refine ⟨fun r k hr => ?_, fun r k => ?_⟩
  · fin_cases r
    · simp only [Fin.zero_eta, (hsg k).1] at hr
      by_cases e : inA a k = true
      · simp [e] at hr
      · exact ((hA k).2 (by simpa using e)).1
    · simp only [Fin.mk_one, (hsg k).2.1] at hr
      by_cases e : inA a k = true
      · exact ((hA k).1 e).1
      · simp [e] at hr
    · simp only [Fin.reduceFinMk, (hsg k).2.2.1] at hr
      by_cases e : uOf Y k = true
      · exfalso; simp only [e, if_true, bsg] at hr; split_ifs at hr <;> norm_num at hr
      · simpa [uOf] using e
    · simp only [Fin.reduceFinMk, (hsg k).2.2.2] at hr
      by_cases e : uOf Y k = true
      · exact hz k (by simpa [uOf] using e)
      · exfalso; simp only [e, if_false, Bool.false_eq_true, bsg] at hr; split_ifs at hr <;> norm_num at hr
  · fin_cases r
    · simp only [Fin.zero_eta, (hsg k).1]
      by_cases e : inA a k = true
      · simpa [e] using ((hA k).1 e).2
      · simp [e]
    · simp only [Fin.mk_one, (hsg k).2.1]
      by_cases e : inA a k = true
      · simp [e]
      · simpa [e] using ((hA k).2 (by simpa using e)).2
    · simp only [Fin.reduceFinMk, (hsg k).2.2.1]
      by_cases e : uOf Y k = true
      · simp only [e, if_true, bsg, decide_eq_true_eq]
        split_ifs with e' <;> push_cast <;> nlinarith
      · simp [e]
    · simp only [Fin.reduceFinMk, (hsg k).2.2.2]
      by_cases e : uOf Y k = true
      · simp [e]
      · simp only [e, if_false, Bool.false_eq_true, bsg, decide_eq_true_eq]
        split_ifs with e' <;> push_cast <;> nlinarith

/-- **Lemma D1-cases8**: a frame with `Pre8` has, after the moves, the sign pattern of a case
in normal form. -/
theorem reduce8 {Y : M4} (h : Pre8 Y) : ∃ Y' : M4, ∃ c : Code, |Y'.det| = |Y.det| ∧ Good8 Y' ∧
    CodeOK c = true ∧ Matches (sgOf c) Y' := by
  obtain ⟨Y1, h1, hd1, a, hA⟩ := stepA h
  obtain ⟨Y2, h2, hd2, hA2, hp2, hp3⟩ := stepB h1 hA
  obtain ⟨hc, hm⟩ := code_of h2 hA2 hp2 hp3
  exact ⟨Y2, codeOf Y2 a, by rw [hd2, hd1], h2.1, hc, hm⟩

end BoxSearch

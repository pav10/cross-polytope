import CrossPolytope.Basic
import Mathlib.Tactic

/-!
# Proposition C-30, the real-arithmetic core (paper §5.4, Steps 2–5)

`Z` is a frame of stratum `30` after the normalisation of Step 1: the rows `1, 2, 3` (0-based) are nonnegative
with coordinate sum `2`, and the six short vectors `v_{ijl}`, `w_{ijl}` give the cost inequalities `(V)`, `(W)`
(`H30`). The main coordinates of Step 2 are put on the diagonal by a column permutation (`hd`), so `t = 0`.

Two simplifications of the paper's argument:
* Lemma C-block (3) is not needed: from (1), (2) and `Σ_f ≤ L`, the case `Y + L ≤ 1` gives `|det X| ≥ 8` in one
  line (`det_ge_eight`); this covers Step 4 and the first case of Step 5.
* In Step 5, `c⁺` and `c⁻` are replaced by their bounds `4Σ_f` and `Σ_e/2`.
-/

open Matrix

namespace CrossPolytope

/-! ## Positive and negative parts -/

noncomputable def pp (x : ℝ) : ℝ := max x 0
noncomputable def nn (x : ℝ) : ℝ := max (-x) 0

lemma pp_nonneg (x : ℝ) : 0 ≤ pp x := le_max_right _ _
lemma nn_nonneg (x : ℝ) : 0 ≤ nn x := le_max_right _ _

lemma pp_nn (x : ℝ) : pp x - nn x = x ∧ pp x + nn x = |x| ∧ (pp x = 0 ∨ nn x = 0) := by
  unfold pp nn
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; simp
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; simp

lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide

/-! ## The three triples -/

/-- The cyclic rotations of `(1, 2, 3)` (the paper's `(2, 3, 4)`). -/
def Trip (i j l : Fin 4) : Prop := (i = 1 ∧ j = 2 ∧ l = 3) ∨ (i = 2 ∧ j = 3 ∧ l = 1) ∨ (i = 3 ∧ j = 1 ∧ l = 2)

lemma trip123 : Trip 1 2 3 := Or.inl ⟨rfl, rfl, rfl⟩
lemma trip231 : Trip 2 3 1 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
lemma trip312 : Trip 3 1 2 := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

lemma Trip.rot {i j l : Fin 4} (h : Trip i j l) : Trip j l i := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [trip231, trip312, trip123]

lemma Trip.ne {i j l : Fin 4} (h : Trip i j l) : i ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

lemma Trip.sum {i j l : Fin 4} (h : Trip i j l) (g : Fin 4 → ℝ) : g 0 + g 1 + g 2 + g 3 = g 0 + g i + g j + g l := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

/-! ## The cost inequalities -/

/-- The cost of the column `k` in `(V)` for the triple `(i, j, l)`. -/
noncomputable def cV (Z : Mat) (i j l k : Fin 4) : ℝ :=
  min (Z i k + 4 * Z j k + 3 * pp (Z 0 k)) (2 * Z l k + 3 * nn (Z 0 k))

/-- The cost of the column `k` in `(W)` for the triple `(i, j, l)`. -/
noncomputable def cW (Z : Mat) (i j l k : Fin 4) : ℝ :=
  min (Z i k + 3 * pp (Z 0 k)) (5 * Z j k + 2 * Z l k + 3 * nn (Z 0 k))

/-- The hypotheses of Steps 2–5 (the output of Step 1). -/
structure H30 (Z : Mat) : Prop where
  nonneg : ∀ a, a ≠ 0 → ∀ k, 0 ≤ Z a k
  rowsum : ∀ a, a ≠ 0 → Z a 0 + Z a 1 + Z a 2 + Z a 3 = 2
  norm : |Z 0 0| + |Z 0 1| + |Z 0 2| + |Z 0 3| = 2
  hV : ∀ i j l, Trip i j l → cV Z i j l 0 + cV Z i j l 1 + cV Z i j l 2 + cV Z i j l 3 ≤ 1
  hW : ∀ i j l, Trip i j l → cW Z i j l 0 + cW Z i j l 1 + cW Z i j l 2 + cW Z i j l 3 ≤ 2

lemma min_eqN {P N R : ℝ} (h : min P N ≤ R) (hP : R < P) : min P N = N := by
  rcases min_choice P N with e | e
  · rw [e] at h; linarith
  · exact e

lemma min_eqP {P N R : ℝ} (h : min P N ≤ R) (hN : R < N) : min P N = P := by
  rcases min_choice P N with e | e
  · exact e
  · rw [e] at h; linarith

section steps

variable {Z : Mat} (h : H30 Z)
include h

lemma H30.le2 {a : Fin 4} (ha : a ≠ 0) (k : Fin 4) : Z a k ≤ 2 := by
  have hs := h.rowsum a ha
  have n := h.nonneg a ha
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> linarith [n 0, n 1, n 2, n 3]

lemma cV_nonneg {i j l : Fin 4} (hT : Trip i j l) (k : Fin 4) : 0 ≤ cV Z i j l k := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  exact le_min (by linarith [h.nonneg i hi k, h.nonneg j hj k, pp_nonneg (Z 0 k)])
    (by linarith [h.nonneg l hl k, nn_nonneg (Z 0 k)])

lemma cW_nonneg {i j l : Fin 4} (hT : Trip i j l) (k : Fin 4) : 0 ≤ cW Z i j l k := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  exact le_min (by linarith [h.nonneg i hi k, pp_nonneg (Z 0 k)])
    (by linarith [h.nonneg j hj k, h.nonneg l hl k, nn_nonneg (Z 0 k)])

lemma cV_le {i j l : Fin 4} (hT : Trip i j l) (k : Fin 4) : cV Z i j l k ≤ 1 := by
  have hs : ∑ k, cV Z i j l k ≤ 1 := by rw [Fin.sum_univ_four]; exact h.hV i j l hT
  exact (Finset.single_le_sum (fun k _ => cV_nonneg h hT k) (Finset.mem_univ k)).trans hs

lemma cW_le {i j l : Fin 4} (hT : Trip i j l) (k : Fin 4) : cW Z i j l k ≤ 2 := by
  have hs : ∑ k, cW Z i j l k ≤ 2 := by rw [Fin.sum_univ_four]; exact h.hW i j l hT
  exact (Finset.single_le_sum (fun k _ => cW_nonneg h hT k) (Finset.mem_univ k)).trans hs

lemma hV' {i j l : Fin 4} (hT : Trip i j l) : cV Z i j l 0 + cV Z i j l i + cV Z i j l j + cV Z i j l l ≤ 1 := by
  rw [← hT.sum (cV Z i j l)]; exact h.hV i j l hT

lemma hW' {i j l : Fin 4} (hT : Trip i j l) : cW Z i j l 0 + cW Z i j l i + cW Z i j l j + cW Z i j l l ≤ 2 := by
  rw [← hT.sum (cW Z i j l)]; exact h.hW i j l hT

lemma rowsum' {i j l a : Fin 4} (hT : Trip i j l) (ha : a ≠ 0) : Z a 0 + Z a i + Z a j + Z a l = 2 := by
  rw [← hT.sum (Z a)]; exact h.rowsum a ha

/-- Step 2: every row `X_j` has an entry greater than `1/2`. -/
lemma big_entry {i j l : Fin 4} (hT : Trip i j l) : ∃ k, 1 / 2 < Z j k := by
  by_contra hc
  push Not at hc
  obtain ⟨hi, hj, hl⟩ := hT.ne
  have hs := h.rowsum j hj
  have key : ∀ k, Z l k ≤ cV Z i j l k := fun k => by
    have : 1 / 2 ≤ Z j k := by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;> linarith [hc 0, hc 1, hc 2, hc 3]
    exact le_min (by linarith [h.nonneg i hi k, pp_nonneg (Z 0 k), h.le2 hl k])
      (by linarith [h.nonneg l hl k, nn_nonneg (Z 0 k)])
  linarith [key 0, key 1, key 2, key 3, h.rowsum l hl, h.hV i j l hT]

/-- Step 2, `(C-overlap)` at one column. -/
lemma not_two_big {i j l : Fin 4} (hT : Trip i j l) (k : Fin 4) (hj : 1 / 2 < Z j k) (hl : 1 / 2 < Z l k) :
    False := by
  obtain ⟨hi, -, -⟩ := hT.ne
  have : 1 < cV Z i j l k := lt_min (by linarith [h.nonneg i hi k, pp_nonneg (Z 0 k)])
    (by linarith [nn_nonneg (Z 0 k)])
  linarith [cV_le h hT k]

variable (hd : ∀ a, a ≠ 0 → 1 / 2 < Z a a)
include hd

lemma off_half {i j l : Fin 4} (hT : Trip i j l) : Z l j ≤ 1 / 2 ∧ Z j l ≤ 1 / 2 := by
  obtain ⟨-, hj, hl⟩ := hT.ne
  constructor
  · by_contra c; push Not at c; exact not_two_big h hT j (hd j hj) c
  · by_contra c; push Not at c; exact not_two_big h hT l c (hd l hl)

lemma y_small {i j l : Fin 4} (hT : Trip i j l) : 3 * pp (Z 0 l) ≤ 1 ∧ 3 * nn (Z 0 j) ≤ 1 := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  constructor
  · by_contra c; push Not at c
    have : 1 < cV Z i j l l := lt_min (by linarith [h.nonneg i hi l, h.nonneg j hj l])
      (by linarith [hd l hl, nn_nonneg (Z 0 l)])
    linarith [cV_le h hT l]
  · by_contra c; push Not at c
    have : 1 < cV Z i j l j := lt_min (by linarith [h.nonneg i hi j, hd j hj, pp_nonneg (Z 0 j)])
      (by linarith [h.nonneg l hl j])
    linarith [cV_le h hT j]

lemma y_small_all {a : Fin 4} (ha : a ≠ 0) : pp (Z 0 a) + nn (Z 0 a) ≤ 1 / 3 := by
  have key : 3 * pp (Z 0 a) ≤ 1 ∧ 3 * nn (Z 0 a) ≤ 1 := by
    rcases fin4_cases a with rfl | rfl | rfl | rfl
    · exact absurd rfl ha
    · exact ⟨(y_small h hd trip231).1, (y_small h hd trip312).2⟩
    · exact ⟨(y_small h hd trip312).1, (y_small h hd trip123).2⟩
    · exact ⟨(y_small h hd trip123).1, (y_small h hd trip231).2⟩
  rcases (pp_nn (Z 0 a)).2.2 with e | e <;> rw [e] <;> linarith

lemma x0_big : 1 ≤ pp (Z 0 0) + nn (Z 0 0) := by
  have := h.norm
  rw [← (pp_nn _).2.1, ← (pp_nn _).2.1, ← (pp_nn _).2.1, ← (pp_nn _).2.1] at this
  linarith [y_small_all h hd (a := 1) (by decide), y_small_all h hd (a := 2) (by decide),
    y_small_all h hd (a := 3) (by decide)]

/-- Step 2, `d_l > 1`, when `x_t > 0`. -/
lemma d_big_pos {i j l : Fin 4} (hT : Trip i j l) (hpos : 1 ≤ pp (Z 0 0)) : 1 < Z l l := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  have hV := hV' h hT
  have o1 := off_half h hd hT
  have o2 := off_half h hd hT.rot
  have hsl := rowsum' h hT hl
  have cj : 2 * Z l j ≤ cV Z i j l j := le_min (by linarith [h.nonneg i hi j, hd j hj, pp_nonneg (Z 0 j)])
    (by linarith [nn_nonneg (Z 0 j)])
  have c0 : 2 * Z l 0 ≤ cV Z i j l 0 := le_min
    (by linarith [h.nonneg i hi 0, h.nonneg j hj 0, h.nonneg l hl i, h.nonneg l hl j, hd l hl])
    (by linarith [nn_nonneg (Z 0 0)])
  have cl := cV_nonneg h hT l
  rcases le_total (2 * Z l i) (Z i i) with c | c
  · have ci : 2 * Z l i ≤ cV Z i j l i := le_min (by linarith [h.nonneg j hj i, pp_nonneg (Z 0 i)])
      (by linarith [nn_nonneg (Z 0 i)])
    linarith
  · have ci : Z i i ≤ cV Z i j l i := le_min (by linarith [h.nonneg j hj i, pp_nonneg (Z 0 i)])
      (by linarith [nn_nonneg (Z 0 i)])
    linarith [hd i hi]

/-- Step 2, `f_j ≤ 1/4`, when `x_t < 0`. -/
lemma f_small_neg {i j l : Fin 4} (hT : Trip i j l) (hneg : 1 ≤ nn (Z 0 0)) : 4 * Z j 0 ≤ 1 := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  by_contra c; push Not at c
  have : 1 < cV Z i j l 0 := lt_min (by linarith [h.nonneg i hi 0, pp_nonneg (Z 0 0)])
    (by linarith [h.nonneg l hl 0])
  linarith [cV_le h hT 0]

/-- Step 2, `d_l > 1`, when `x_t < 0`. -/
lemma d_big_neg {i j l : Fin 4} (hT : Trip i j l) (hneg : 1 ≤ nn (Z 0 0)) : 1 < Z l l := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  have hf := f_small_neg h hd hT.rot hneg
  have hV := hV' h hT
  have o1 := off_half h hd hT
  have o2 := off_half h hd hT.rot
  have hsl := rowsum' h hT hl
  have cj : 2 * Z l j ≤ cV Z i j l j := le_min (by linarith [h.nonneg i hi j, hd j hj, pp_nonneg (Z 0 j)])
    (by linarith [nn_nonneg (Z 0 j)])
  have c0 := cV_nonneg h hT 0
  have cl := cV_nonneg h hT l
  rcases le_total (2 * Z l i) (Z i i) with c | c
  · have ci : 2 * Z l i ≤ cV Z i j l i := le_min (by linarith [h.nonneg j hj i, pp_nonneg (Z 0 i)])
      (by linarith [nn_nonneg (Z 0 i)])
    linarith
  · have ci : Z i i ≤ cV Z i j l i := le_min (by linarith [h.nonneg j hj i, pp_nonneg (Z 0 i)])
      (by linarith [nn_nonneg (Z 0 i)])
    linarith [hd i hi]

/-- Step 3, `x_t > 0`: the inequalities `(V⁺)` and `(W⁺)` or `(F⁺)`. -/
lemma step3_pos {i j l : Fin 4} (hT : Trip i j l) (hdd : 1 < Z i i ∧ 1 < Z j j ∧ 1 < Z l l)
    (hpos : 1 ≤ pp (Z 0 0)) (hn : nn (Z 0 0) = 0) :
    (2 * Z l i + 3 * nn (Z 0 i)) + (2 * Z l j + 3 * nn (Z 0 j)) + (Z i l + 4 * Z j l + 3 * pp (Z 0 l)) +
      2 * Z l 0 ≤ 1 ∧
    ((5 * Z j i + 2 * Z l i + 3 * nn (Z 0 i)) + (Z i j + 3 * pp (Z 0 j)) + (Z i l + 3 * pp (Z 0 l)) +
        (5 * Z j 0 + 2 * Z l 0) ≤ 2 ∨
      (Z i i + 3 * pp (Z 0 i)) + (Z i j + 3 * pp (Z 0 j)) + (Z i l + 3 * pp (Z 0 l)) + (5 * Z j 0 + 2 * Z l 0) ≤ 2) := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  obtain ⟨d1, d2, d3⟩ := hdd
  have n := fun a ha k => h.nonneg a ha k
  have vi : cV Z i j l i = 2 * Z l i + 3 * nn (Z 0 i) :=
    min_eqN (cV_le h hT i) (by linarith [n j hj i, pp_nonneg (Z 0 i)])
  have vj : cV Z i j l j = 2 * Z l j + 3 * nn (Z 0 j) :=
    min_eqN (cV_le h hT j) (by linarith [n i hi j, pp_nonneg (Z 0 j)])
  have vl : cV Z i j l l = Z i l + 4 * Z j l + 3 * pp (Z 0 l) :=
    min_eqP (cV_le h hT l) (by linarith [nn_nonneg (Z 0 l)])
  have v0 : cV Z i j l 0 = 2 * Z l 0 + 3 * nn (Z 0 0) :=
    min_eqN (cV_le h hT 0) (by linarith [n i hi 0, n j hj 0])
  have wj : cW Z i j l j = Z i j + 3 * pp (Z 0 j) :=
    min_eqP (cW_le h hT j) (by linarith [n l hl j, nn_nonneg (Z 0 j)])
  have wl : cW Z i j l l = Z i l + 3 * pp (Z 0 l) :=
    min_eqP (cW_le h hT l) (by linarith [n j hj l, nn_nonneg (Z 0 l)])
  have w0 : cW Z i j l 0 = 5 * Z j 0 + 2 * Z l 0 + 3 * nn (Z 0 0) :=
    min_eqN (cW_le h hT 0) (by linarith [n i hi 0])
  have hV := hV' h hT
  have hW := hW' h hT
  rw [hn] at v0 w0
  refine ⟨by linarith, ?_⟩
  rcases le_total (5 * Z j i + 2 * Z l i + 3 * nn (Z 0 i)) (Z i i + 3 * pp (Z 0 i)) with c | c
  · have wi : cW Z i j l i = 5 * Z j i + 2 * Z l i + 3 * nn (Z 0 i) := min_eq_right c
    left; linarith
  · have wi : cW Z i j l i = Z i i + 3 * pp (Z 0 i) := min_eq_left c
    right; linarith

/-- Step 3, `x_t < 0`: the inequalities `(V⁻)` and `(W⁻)` or `(F⁻)`. -/
lemma step3_neg {i j l : Fin 4} (hT : Trip i j l) (hdd : 1 < Z i i ∧ 1 < Z j j ∧ 1 < Z l l)
    (hneg : 1 ≤ nn (Z 0 0)) (hp : pp (Z 0 0) = 0) :
    (2 * Z l i + 3 * nn (Z 0 i)) + (2 * Z l j + 3 * nn (Z 0 j)) + (Z i l + 4 * Z j l + 3 * pp (Z 0 l)) +
      (Z i 0 + 4 * Z j 0) ≤ 1 ∧
    ((5 * Z j i + 2 * Z l i + 3 * nn (Z 0 i)) + (Z i j + 3 * pp (Z 0 j)) + (Z i l + 3 * pp (Z 0 l)) + Z i 0 ≤ 2 ∨
      (Z i i + 3 * pp (Z 0 i)) + (Z i j + 3 * pp (Z 0 j)) + (Z i l + 3 * pp (Z 0 l)) + Z i 0 ≤ 2) := by
  obtain ⟨hi, hj, hl⟩ := hT.ne
  obtain ⟨d1, d2, d3⟩ := hdd
  have n := fun a ha k => h.nonneg a ha k
  have vi : cV Z i j l i = 2 * Z l i + 3 * nn (Z 0 i) :=
    min_eqN (cV_le h hT i) (by linarith [n j hj i, pp_nonneg (Z 0 i)])
  have vj : cV Z i j l j = 2 * Z l j + 3 * nn (Z 0 j) :=
    min_eqN (cV_le h hT j) (by linarith [n i hi j, pp_nonneg (Z 0 j)])
  have vl : cV Z i j l l = Z i l + 4 * Z j l + 3 * pp (Z 0 l) :=
    min_eqP (cV_le h hT l) (by linarith [nn_nonneg (Z 0 l)])
  have v0 : cV Z i j l 0 = Z i 0 + 4 * Z j 0 + 3 * pp (Z 0 0) :=
    min_eqP (cV_le h hT 0) (by linarith [n l hl 0])
  have wj : cW Z i j l j = Z i j + 3 * pp (Z 0 j) :=
    min_eqP (cW_le h hT j) (by linarith [n l hl j, nn_nonneg (Z 0 j)])
  have wl : cW Z i j l l = Z i l + 3 * pp (Z 0 l) :=
    min_eqP (cW_le h hT l) (by linarith [n j hj l, nn_nonneg (Z 0 l)])
  have w0 : cW Z i j l 0 = Z i 0 + 3 * pp (Z 0 0) :=
    min_eqP (cW_le h hT 0) (by linarith [n j hj 0, n l hl 0])
  have hV := hV' h hT
  have hW := hW' h hT
  rw [hp] at v0 w0
  refine ⟨by linarith, ?_⟩
  rcases le_total (5 * Z j i + 2 * Z l i + 3 * nn (Z 0 i)) (Z i i + 3 * pp (Z 0 i)) with c | c
  · have wi : cW Z i j l i = 5 * Z j i + 2 * Z l i + 3 * nn (Z 0 i) := min_eq_right c
    left; linarith
  · have wi : cW Z i j l i = Z i i + 3 * pp (Z 0 i) := min_eq_left c
    right; linarith

end steps

/-! ## Lemma C-block (1) and (2) -/

def det3 (a b c d e f g h i : ℝ) : ℝ := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- The block `K` of the rows and columns `1, 2, 3`. -/
def Kd (Z : Mat) : ℝ := det3 (Z 1 1) (Z 1 2) (Z 1 3) (Z 2 1) (Z 2 2) (Z 2 3) (Z 3 1) (Z 3 2) (Z 3 3)
/-- `K_r`: the column `r` of `K` replaced by `f = (Z 1 0, Z 2 0, Z 3 0)`. -/
def K1 (Z : Mat) : ℝ := det3 (Z 1 0) (Z 1 2) (Z 1 3) (Z 2 0) (Z 2 2) (Z 2 3) (Z 3 0) (Z 3 2) (Z 3 3)
def K2 (Z : Mat) : ℝ := det3 (Z 1 1) (Z 1 0) (Z 1 3) (Z 2 1) (Z 2 0) (Z 2 3) (Z 3 1) (Z 3 0) (Z 3 3)
def K3 (Z : Mat) : ℝ := det3 (Z 1 1) (Z 1 2) (Z 1 0) (Z 2 1) (Z 2 2) (Z 2 0) (Z 3 1) (Z 3 2) (Z 3 0)

/-- `(C-detX)`: the expansion of `det X` along its first row. -/
lemma det_expand (Z : Mat) : Z.det = Z 0 0 * Kd Z - Z 0 1 * K1 Z - Z 0 2 * K2 Z - Z 0 3 * K3 Z := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three, submatrix_apply, Fin.succAbove, Kd, K1, K2, K3, det3]
  simp
  ring

/-- Lemma C-block (1), with the diagonal written through the row sums. -/
lemma block_det {e12 e13 e21 e23 e31 e32 f1 f2 f3 : ℝ} (h12 : 0 ≤ e12) (h13 : 0 ≤ e13) (h21 : 0 ≤ e21)
    (h23 : 0 ≤ e23) (h31 : 0 ≤ e31) (h32 : 0 ≤ e32) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hf3 : 0 ≤ f3)
    (hd1 : 0 ≤ 2 - e12 - e13 - f1) (hd2 : 0 ≤ 2 - e21 - e23 - f2) (hd3 : 0 ≤ 2 - e31 - e32 - f3) :
    8 - 4 * (e12 + e13 + e21 + e23 + e31 + e32 + f1 + f2 + f3) ≤
      det3 (2 - e12 - e13 - f1) e12 e13 e21 (2 - e21 - e23 - f2) e23 e31 e32 (2 - e31 - e32 - f3) := by
  -- `N = K + diag f` has row sums `2`: `det N = 8 - 4 Σ s + 2 σ₂(2I - N)`; then lower the diagonal of `N`
  have e : det3 (2 - e12 - e13 - f1) e12 e13 e21 (2 - e21 - e23 - f2) e23 e31 e32 (2 - e31 - e32 - f3) =
      8 - 4 * (e12 + e13 + e21 + e23 + e31 + e32) + 2 * (((e12 + e13) * (e21 + e23) - e12 * e21) +
        ((e12 + e13) * (e31 + e32) - e13 * e31) + ((e21 + e23) * (e31 + e32) - e23 * e32)) -
      f1 * ((2 - e21 - e23) * (2 - e31 - e32) - e23 * e32) -
      f2 * ((2 - e12 - e13 - f1) * (2 - e31 - e32) - e13 * e31) -
      f3 * ((2 - e12 - e13 - f1) * (2 - e21 - e23 - f2) - e12 * e21) := by
    unfold det3; ring
  rw [e]
  have a1 : e12 * e21 ≤ (e12 + e13) * (e21 + e23) := mul_le_mul (by linarith) (by linarith) h21 (by linarith)
  have a2 : e13 * e31 ≤ (e12 + e13) * (e31 + e32) := mul_le_mul (by linarith) (by linarith) h31 (by linarith)
  have a3 : e23 * e32 ≤ (e21 + e23) * (e31 + e32) := mul_le_mul (by linarith) (by linarith) h32 (by linarith)
  have b1 : (2 - e21 - e23) * (2 - e31 - e32) ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) (by linarith)
    (by norm_num)
  have b2 : (2 - e12 - e13 - f1) * (2 - e31 - e32) ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith)
    (by linarith) (by norm_num)
  have b3 : (2 - e12 - e13 - f1) * (2 - e21 - e23 - f2) ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) hd2
    (by norm_num)
  have m1 : f1 * ((2 - e21 - e23) * (2 - e31 - e32) - e23 * e32) ≤ f1 * 4 :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h23 h32]) hf1
  have m2 : f2 * ((2 - e12 - e13 - f1) * (2 - e31 - e32) - e13 * e31) ≤ f2 * 4 :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h13 h31]) hf2
  have m3 : f3 * ((2 - e12 - e13 - f1) * (2 - e21 - e23 - f2) - e12 * e21) ≤ f3 * 4 :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h12 h21]) hf3
  linarith

lemma minor4 {a b c d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2) (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hd : 0 ≤ d) (hd' : d ≤ 2) : |a * b - c * d| ≤ 4 := by
  have h1 : a * b ≤ 2 * 2 := mul_le_mul ha' hb' hb (by norm_num)
  have h2 : c * d ≤ 2 * 2 := mul_le_mul hc' hd' hd (by norm_num)
  exact abs_le.2 ⟨by nlinarith [mul_nonneg ha hb], by nlinarith [mul_nonneg hc hd]⟩

/-- The expansion of `K_r` along its column `r`. -/
def colExp (fr fb fc db dc ebc ecb erb erc : ℝ) : ℝ :=
  fr * (db * dc - ebc * ecb) - fb * (erb * dc - erc * ecb) + fc * (erb * ebc - erc * db)

lemma K1_eq (Z : Mat) : K1 Z = colExp (Z 1 0) (Z 2 0) (Z 3 0) (Z 2 2) (Z 3 3) (Z 2 3) (Z 3 2) (Z 1 2) (Z 1 3) := by
  unfold K1 colExp det3; ring
lemma K2_eq (Z : Mat) : K2 Z = colExp (Z 2 0) (Z 3 0) (Z 1 0) (Z 3 3) (Z 1 1) (Z 3 1) (Z 1 3) (Z 2 3) (Z 2 1) := by
  unfold K2 colExp det3; ring
lemma K3_eq (Z : Mat) : K3 Z = colExp (Z 3 0) (Z 1 0) (Z 2 0) (Z 1 1) (Z 2 2) (Z 1 2) (Z 2 1) (Z 3 1) (Z 3 2) := by
  unfold K3 colExp det3; ring

/-- Lemma C-block (2), first part. -/
lemma colExp_abs {fr fb fc db dc ebc ecb erb erc : ℝ} (hfr : 0 ≤ fr) (hfb : 0 ≤ fb) (hfc : 0 ≤ fc)
    (h : ∀ x ∈ [db, dc, ebc, ecb, erb, erc], 0 ≤ x ∧ x ≤ 2) :
    |colExp fr fb fc db dc ebc ecb erb erc| ≤ 4 * (fr + fb + fc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨g1, g2⟩⟩ := h
  have m1 := abs_le.1 (minor4 a1 a2 b1 b2 c1 c2 d1 d2)
  have m2 := abs_le.1 (minor4 e1 e2 b1 b2 g1 g2 d1 d2)
  have m3 := abs_le.1 (minor4 e1 e2 c1 c2 g1 g2 a1 a2)
  unfold colExp
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left m1.1 hfr, mul_le_mul_of_nonneg_left m2.2 hfb,
      mul_le_mul_of_nonneg_left m3.1 hfc]
  · nlinarith [mul_le_mul_of_nonneg_left m1.2 hfr, mul_le_mul_of_nonneg_left m2.1 hfb,
      mul_le_mul_of_nonneg_left m3.2 hfc]

/-- Lemma C-block (2), second part, for `f ≤ 1/4`. -/
lemma colExp_low {fr fb fc db dc ebc ecb erb erc : ℝ} (hfr : 0 ≤ fr) (hfb : 0 ≤ fb) (hfb' : fb ≤ 1 / 4)
    (hfc : 0 ≤ fc) (hfc' : fc ≤ 1 / 4) (hdb : 1 ≤ db) (hdb' : db ≤ 2) (hdc : 1 ≤ dc) (hdc' : dc ≤ 2)
    (hebc : 0 ≤ ebc) (hebc' : ebc ≤ 1) (hecb : 0 ≤ ecb) (hecb' : ecb ≤ 1) (herb : 0 ≤ erb) (herc : 0 ≤ erc) :
    -(erb + erc) / 2 ≤ colExp fr fb fc db dc ebc ecb erb erc := by
  unfold colExp
  have t1 : 0 ≤ fr * (db * dc - ebc * ecb) := mul_nonneg hfr (by nlinarith [mul_le_mul hebc' hecb' hecb zero_le_one])
  have t2 : fb * (erb * dc) ≤ 1 / 4 * (erb * 2) :=
    mul_le_mul hfb' (mul_le_mul_of_nonneg_left hdc' herb) (by positivity) (by norm_num)
  have t3 : fc * (erc * db) ≤ 1 / 4 * (erc * 2) :=
    mul_le_mul hfc' (mul_le_mul_of_nonneg_left hdb' herc) (by positivity) (by norm_num)
  have t4 : 0 ≤ fb * (erc * ecb) := by positivity
  have t5 : 0 ≤ fc * (erb * ebc) := by positivity
  nlinarith

/-! ## The determinant bounds -/

section det

variable {Z : Mat} (h : H30 Z)
include h

lemma Kd_ge : 8 - 4 * (6 - Z 1 1 - Z 2 2 - Z 3 3) ≤ Kd Z := by
  have n := fun a ha k => h.nonneg a ha k
  have r1 := h.rowsum 1 (by decide)
  have r2 := h.rowsum 2 (by decide)
  have r3 := h.rowsum 3 (by decide)
  have e1 : Z 1 1 = 2 - Z 1 2 - Z 1 3 - Z 1 0 := by linarith
  have e2 : Z 2 2 = 2 - Z 2 1 - Z 2 3 - Z 2 0 := by linarith
  have e3 : Z 3 3 = 2 - Z 3 1 - Z 3 2 - Z 3 0 := by linarith
  have := block_det (n 1 (by decide) 2) (n 1 (by decide) 3) (n 2 (by decide) 1) (n 2 (by decide) 3)
    (n 3 (by decide) 1) (n 3 (by decide) 2) (n 1 (by decide) 0) (n 2 (by decide) 0) (n 3 (by decide) 0)
    (by linarith [n 1 (by decide) 1]) (by linarith [n 2 (by decide) 2]) (by linarith [n 3 (by decide) 3])
  unfold Kd
  rw [e1, e2, e3]
  linarith

lemma K_abs : |K1 Z| ≤ 4 * (Z 1 0 + Z 2 0 + Z 3 0) ∧ |K2 Z| ≤ 4 * (Z 1 0 + Z 2 0 + Z 3 0) ∧
    |K3 Z| ≤ 4 * (Z 1 0 + Z 2 0 + Z 3 0) := by
  have b : ∀ a, a ≠ 0 → ∀ k, 0 ≤ Z a k ∧ Z a k ≤ 2 := fun a ha k => ⟨h.nonneg a ha k, h.le2 ha k⟩
  have n := fun a ha k => h.nonneg a ha k
  refine ⟨?_, ?_, ?_⟩
  · rw [K1_eq]
    exact colExp_abs (n 1 (by decide) 0) (n 2 (by decide) 0) (n 3 (by decide) 0) (by simp [b])
  · rw [K2_eq]
    have := colExp_abs (n 2 (by decide) 0) (n 3 (by decide) 0) (n 1 (by decide) 0) (db := Z 3 3) (dc := Z 1 1)
      (ebc := Z 3 1) (ecb := Z 1 3) (erb := Z 2 3) (erc := Z 2 1) (by simp [b])
    linarith
  · rw [K3_eq]
    have := colExp_abs (n 3 (by decide) 0) (n 1 (by decide) 0) (n 2 (by decide) 0) (db := Z 1 1) (dc := Z 2 2)
      (ebc := Z 1 2) (ecb := Z 2 1) (erb := Z 3 1) (erc := Z 3 2) (by simp [b])
    linarith

/-- Step 4 and the first case of Step 5: `Y + L ≤ 1` gives `|det X| ≥ 8` (Lemma C-block (1), (2)). -/
lemma det_ge_eight (hYL : |Z 0 1| + |Z 0 2| + |Z 0 3| + (6 - Z 1 1 - Z 2 2 - Z 3 3) ≤ 1) : 8 ≤ |Z.det| := by
  have n := fun a ha k => h.nonneg a ha k
  have hK := Kd_ge h
  obtain ⟨a1, a2, a3⟩ := K_abs h
  have hFL : Z 1 0 + Z 2 0 + Z 3 0 ≤ 6 - Z 1 1 - Z 2 2 - Z 3 3 := by
    linarith [h.rowsum 1 (by decide), h.rowsum 2 (by decide), h.rowsum 3 (by decide), n 1 (by decide) 2,
      n 1 (by decide) 3, n 2 (by decide) 1, n 2 (by decide) 3, n 3 (by decide) 1, n 3 (by decide) 2]
  have hF0 : 0 ≤ Z 1 0 + Z 2 0 + Z 3 0 := by linarith [n 1 (by decide) 0, n 2 (by decide) 0, n 3 (by decide) 0]
  have hY0 : 0 ≤ |Z 0 1| + |Z 0 2| + |Z 0 3| := by positivity
  have hx0 : |Z 0 0| = 2 - (|Z 0 1| + |Z 0 2| + |Z 0 3|) := by linarith [h.norm]
  have tri : |Z 0 0 * Kd Z| ≤ |Z.det| + |Z 0 1 * K1 Z| + |Z 0 2 * K2 Z| + |Z 0 3 * K3 Z| := by
    have : Z 0 0 * Kd Z = Z.det + Z 0 1 * K1 Z + Z 0 2 * K2 Z + Z 0 3 * K3 Z := by rw [det_expand]; ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Kd Z), hx0] at tri
  have b0 : (2 - (|Z 0 1| + |Z 0 2| + |Z 0 3|)) * (8 - 4 * (6 - Z 1 1 - Z 2 2 - Z 3 3)) ≤
      (2 - (|Z 0 1| + |Z 0 2| + |Z 0 3|)) * Kd Z := mul_le_mul_of_nonneg_left hK (by linarith)
  have b1 := mul_le_mul_of_nonneg_left a1 (abs_nonneg (Z 0 1))
  have b2 := mul_le_mul_of_nonneg_left a2 (abs_nonneg (Z 0 2))
  have b3 := mul_le_mul_of_nonneg_left a3 (abs_nonneg (Z 0 3))
  have b4 := mul_le_mul_of_nonneg_left hFL hY0
  nlinarith

omit h in
/-- The final estimate of Step 5 (no `(W)` fails), with `c⁺ = 4 Σ_f` and `c⁻ = Σ_e / 2`. -/
lemma step5_final {D P Nn u1 u2 v : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ Nn) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hv : 0 ≤ v)
    (hD : 8 - 4 * (u1 + u2 + v) ≤ D)
    (sV : 2 * (u1 + u2) + u1 + 4 * u2 + 5 * v + 3 * P + 6 * Nn ≤ 3)
    (sW : 6 * u1 + 3 * u2 + v + 6 * P + 3 * Nn ≤ 6) :
    37 / 5 ≤ 2 * D - P * (D + (u1 + u2) / 2) - Nn * (D + 4 * v) := by
  have hD4 : 4 ≤ D := by linarith
  set u := u1 + u2 with hu
  have hl : 0 ≤ (D + 8 * v - u / 2) / 9 := by linarith
  have hm : 0 ≤ (D + u - 4 * v) / 9 := by linarith
  have e : 2 * D - P * (D + u / 2) - Nn * (D + 4 * v) =
      (D + 8 * v - u / 2) / 9 * (3 - (2 * u + u1 + 4 * u2 + 5 * v + 3 * P + 6 * Nn)) +
      (D + u - 4 * v) / 9 * (6 - (6 * u1 + 3 * u2 + v + 6 * P + 3 * Nn)) +
      (D * (1 + u + 2 / 3 * v) + 4 * v * (u2 + v) - u / 2 * (1 - u1 + v / 3)) := by
    rw [hu]; ring
  rw [e]
  have q1 := mul_nonneg hl (by linarith : 0 ≤ 3 - (2 * u + u1 + 4 * u2 + 5 * v + 3 * P + 6 * Nn))
  have q2 := mul_nonneg hm (by linarith : 0 ≤ 6 - (6 * u1 + 3 * u2 + v + 6 * P + 3 * Nn))
  have q3 := mul_nonneg (by linarith : 0 ≤ D - (8 - 4 * (u + v))) (by linarith : 0 ≤ 1 + u + 2 / 3 * v)
  have q4 : 0 ≤ 4 * v * (u2 + v) := by positivity
  have q5 : 0 ≤ u * u1 := by positivity
  have q6 : u * v ≤ u * (3 / 5) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- `ψ ≥ 37/5` on the triangle `u, v ≥ 0`, `3u + 5v ≤ 3`
  have q7 := mul_nonneg (by positivity : 0 ≤ u) (by linarith : 0 ≤ 3 - 3 * u - 5 * v)
  have q8 := mul_nonneg hv (by linarith : 0 ≤ 3 - 3 * u - 5 * v)
  have q9 := mul_nonneg (by positivity : 0 ≤ u) hv
  nlinarith

/-- Step 5 when `(W)` fails for no triple. -/
lemma det_step5 (hdd : 1 < Z 1 1 ∧ 1 < Z 2 2 ∧ 1 < Z 3 3)
    (hf : 4 * Z 1 0 ≤ 1 ∧ 4 * Z 2 0 ≤ 1 ∧ 4 * Z 3 0 ≤ 1)
    (ho : Z 1 2 ≤ 1 / 2 ∧ Z 1 3 ≤ 1 / 2 ∧ Z 2 1 ≤ 1 / 2 ∧ Z 2 3 ≤ 1 / 2 ∧ Z 3 1 ≤ 1 / 2 ∧ Z 3 2 ≤ 1 / 2)
    (hp0 : pp (Z 0 0) = 0)
    (sV : 2 * ((Z 1 3 + Z 3 2 + Z 2 1) + (Z 2 3 + Z 1 2 + Z 3 1)) + (Z 1 3 + Z 3 2 + Z 2 1) +
      4 * (Z 2 3 + Z 1 2 + Z 3 1) + 5 * (Z 1 0 + Z 2 0 + Z 3 0) +
      3 * (pp (Z 0 1) + pp (Z 0 2) + pp (Z 0 3)) + 6 * (nn (Z 0 1) + nn (Z 0 2) + nn (Z 0 3)) ≤ 3)
    (sW : 6 * (Z 1 3 + Z 3 2 + Z 2 1) + 3 * (Z 2 3 + Z 1 2 + Z 3 1) + (Z 1 0 + Z 2 0 + Z 3 0) +
      6 * (pp (Z 0 1) + pp (Z 0 2) + pp (Z 0 3)) + 3 * (nn (Z 0 1) + nn (Z 0 2) + nn (Z 0 3)) ≤ 6) :
    37 / 5 ≤ |Z.det| := by
  have n := fun a ha k => h.nonneg a ha k
  have b := fun a ha k => h.le2 (a := a) ha k
  obtain ⟨d1, d2, d3⟩ := hdd
  obtain ⟨f1, f2, f3⟩ := hf
  obtain ⟨o12, o13, o21, o23, o31, o32⟩ := ho
  have hD : 8 - 4 * ((Z 1 3 + Z 3 2 + Z 2 1) + (Z 2 3 + Z 1 2 + Z 3 1) + (Z 1 0 + Z 2 0 + Z 3 0)) ≤ Kd Z := by
    linarith [Kd_ge h, h.rowsum 1 (by decide), h.rowsum 2 (by decide), h.rowsum 3 (by decide)]
  have fin := step5_final (D := Kd Z) (by linarith [pp_nonneg (Z 0 1), pp_nonneg (Z 0 2), pp_nonneg (Z 0 3)])
    (by linarith [nn_nonneg (Z 0 1), nn_nonneg (Z 0 2), nn_nonneg (Z 0 3)])
    (by linarith [n 1 (by decide) 3, n 3 (by decide) 2, n 2 (by decide) 1])
    (by linarith [n 2 (by decide) 3, n 1 (by decide) 2, n 3 (by decide) 1])
    (by linarith [n 1 (by decide) 0, n 2 (by decide) 0, n 3 (by decide) 0]) hD sV sW
  -- `K_a ≥ -Σ_e/2` and `K_a ≤ 4 Σ_f`
  have l1 : -(Z 1 2 + Z 1 3) / 2 ≤ K1 Z := by
    rw [K1_eq]; exact colExp_low (n 1 (by decide) 0) (n 2 (by decide) 0) (by linarith) (n 3 (by decide) 0)
      (by linarith) d2.le (b 2 (by decide) 2) d3.le (b 3 (by decide) 3) (n 2 (by decide) 3) (by linarith)
      (n 3 (by decide) 2) (by linarith) (n 1 (by decide) 2) (n 1 (by decide) 3)
  have l2 : -(Z 2 3 + Z 2 1) / 2 ≤ K2 Z := by
    rw [K2_eq]; exact colExp_low (n 2 (by decide) 0) (n 3 (by decide) 0) (by linarith) (n 1 (by decide) 0)
      (by linarith) d3.le (b 3 (by decide) 3) d1.le (b 1 (by decide) 1) (n 3 (by decide) 1) (by linarith)
      (n 1 (by decide) 3) (by linarith) (n 2 (by decide) 3) (n 2 (by decide) 1)
  have l3 : -(Z 3 1 + Z 3 2) / 2 ≤ K3 Z := by
    rw [K3_eq]; exact colExp_low (n 3 (by decide) 0) (n 1 (by decide) 0) (by linarith) (n 2 (by decide) 0)
      (by linarith) d1.le (b 1 (by decide) 1) d2.le (b 2 (by decide) 2) (n 1 (by decide) 2) (by linarith)
      (n 2 (by decide) 1) (by linarith) (n 3 (by decide) 1) (n 3 (by decide) 2)
  obtain ⟨a1, a2, a3⟩ := K_abs h
  set u := (Z 1 3 + Z 3 2 + Z 2 1) + (Z 2 3 + Z 1 2 + Z 3 1)
  set v := Z 1 0 + Z 2 0 + Z 3 0
  have hu : -u / 2 ≤ -(Z 1 2 + Z 1 3) / 2 ∧ -u / 2 ≤ -(Z 2 3 + Z 2 1) / 2 ∧ -u / 2 ≤ -(Z 3 1 + Z 3 2) / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [n 1 (by decide) 2, n 1 (by decide) 3, n 2 (by decide) 1, n 2 (by decide) 3,
      n 3 (by decide) 1, n 3 (by decide) 2]
  have p1 := mul_le_mul_of_nonneg_left (hu.1.trans l1) (pp_nonneg (Z 0 1))
  have p2 := mul_le_mul_of_nonneg_left (hu.2.1.trans l2) (pp_nonneg (Z 0 2))
  have p3 := mul_le_mul_of_nonneg_left (hu.2.2.trans l3) (pp_nonneg (Z 0 3))
  have q1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans a1) (nn_nonneg (Z 0 1))
  have q2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans a2) (nn_nonneg (Z 0 2))
  have q3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans a3) (nn_nonneg (Z 0 3))
  have hx : ∀ k, pp (Z 0 k) - nn (Z 0 k) = Z 0 k := fun k => (pp_nn _).1
  have hn0 : nn (Z 0 0) = 2 - (pp (Z 0 1) + pp (Z 0 2) + pp (Z 0 3)) - (nn (Z 0 1) + nn (Z 0 2) + nn (Z 0 3)) := by
    have := h.norm
    rw [← (pp_nn (Z 0 0)).2.1, ← (pp_nn (Z 0 1)).2.1, ← (pp_nn (Z 0 2)).2.1, ← (pp_nn (Z 0 3)).2.1, hp0] at this
    linarith
  have e : -Z.det = nn (Z 0 0) * Kd Z + pp (Z 0 1) * K1 Z + pp (Z 0 2) * K2 Z + pp (Z 0 3) * K3 Z -
      nn (Z 0 1) * K1 Z - nn (Z 0 2) * K2 Z - nn (Z 0 3) * K3 Z := by
    rw [det_expand]
    linear_combination (Kd Z) * hx 0 - (Kd Z) * hp0 - K1 Z * hx 1 - K2 Z * hx 2 - K3 Z * hx 3
  rw [hn0] at e
  have : -Z.det ≤ |Z.det| := neg_le_abs _
  nlinarith

end det

/-! ## Steps 2–5 -/

/-- **The core of Proposition C-30**: `|det X| ≥ 37/5` for a normalised frame. -/
theorem core30 {Z : Mat} (h : H30 Z) (hd : ∀ a, a ≠ 0 → 1 / 2 < Z a a) : 37 / 5 ≤ |Z.det| := by
  have n := fun a ha k => h.nonneg a ha k
  have hx := x0_big h hd
  have r1 := h.rowsum 1 (by decide)
  have r2 := h.rowsum 2 (by decide)
  have r3 := h.rowsum 3 (by decide)
  have z := fun k => (pp_nn (Z 0 k)).2.1
  have pn := fun k => And.intro (pp_nonneg (Z 0 k)) (nn_nonneg (Z 0 k))
  have nZ : ∀ a, a ≠ 0 → 0 ≤ Z a 0 ∧ 0 ≤ Z a 1 ∧ 0 ≤ Z a 2 ∧ 0 ≤ Z a 3 :=
    fun a ha => ⟨n a ha 0, n a ha 1, n a ha 2, n a ha 3⟩
  obtain ⟨n10, n11, n12, n13⟩ := nZ 1 (by decide)
  obtain ⟨n20, n21, n22, n23⟩ := nZ 2 (by decide)
  obtain ⟨n30, n31, n32, n33⟩ := nZ 3 (by decide)
  obtain ⟨p0, m0⟩ := pn 0
  obtain ⟨p1, m1⟩ := pn 1
  obtain ⟨p2, m2⟩ := pn 2
  obtain ⟨p3, m3⟩ := pn 3
  rcases (pp_nn (Z 0 0)).2.2 with hp0 | hn0
  · -- `x_t < 0`
    have hneg : 1 ≤ nn (Z 0 0) := by linarith
    have hdd : 1 < Z 1 1 ∧ 1 < Z 2 2 ∧ 1 < Z 3 3 :=
      ⟨d_big_neg h hd trip231 hneg, d_big_neg h hd trip312 hneg, d_big_neg h hd trip123 hneg⟩
    obtain ⟨V1, W1⟩ := step3_neg h hd trip123 ⟨hdd.1, hdd.2.1, hdd.2.2⟩ hneg hp0
    obtain ⟨V2, W2⟩ := step3_neg h hd trip231 ⟨hdd.2.1, hdd.2.2, hdd.1⟩ hneg hp0
    obtain ⟨V3, W3⟩ := step3_neg h hd trip312 ⟨hdd.2.2, hdd.1, hdd.2.1⟩ hneg hp0
    have eight : |Z 0 1| + |Z 0 2| + |Z 0 3| + (6 - Z 1 1 - Z 2 2 - Z 3 3) ≤ 1 → 37 / 5 ≤ |Z.det| :=
      fun hYL => by linarith [det_ge_eight h hYL]
    rcases W1 with W1 | W1 <;> rcases W2 with W2 | W2 <;> rcases W3 with W3 | W3
    · have o1 := off_half h hd trip123
      have o2 := off_half h hd trip231
      have o3 := off_half h hd trip312
      exact det_step5 h hdd ⟨f_small_neg h hd trip312 hneg, f_small_neg h hd trip123 hneg,
          f_small_neg h hd trip231 hneg⟩ ⟨o3.2, o2.1, o3.1, o1.2, o2.2, o1.1⟩ hp0 (by linarith) (by linarith)
    all_goals exact eight (by linarith [z 1, z 2, z 3])
  · -- `x_t > 0`
    have hpos : 1 ≤ pp (Z 0 0) := by linarith
    have hdd : 1 < Z 1 1 ∧ 1 < Z 2 2 ∧ 1 < Z 3 3 :=
      ⟨d_big_pos h hd trip231 hpos, d_big_pos h hd trip312 hpos, d_big_pos h hd trip123 hpos⟩
    obtain ⟨V1, W1⟩ := step3_pos h hd trip123 ⟨hdd.1, hdd.2.1, hdd.2.2⟩ hpos hn0
    obtain ⟨V2, W2⟩ := step3_pos h hd trip231 ⟨hdd.2.1, hdd.2.2, hdd.1⟩ hpos hn0
    obtain ⟨V3, W3⟩ := step3_pos h hd trip312 ⟨hdd.2.2, hdd.1, hdd.2.1⟩ hpos hn0
    have : |Z 0 1| + |Z 0 2| + |Z 0 3| + (6 - Z 1 1 - Z 2 2 - Z 3 3) ≤ 1 := by
      rcases W1 with W1 | W1 <;> rcases W2 with W2 | W2 <;> rcases W3 with W3 | W3 <;> linarith [z 1, z 2, z 3]
    linarith [det_ge_eight h this]

end CrossPolytope

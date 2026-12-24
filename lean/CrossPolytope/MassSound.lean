import Mathlib
import CrossPolytope.MassBox
import CrossPolytope.BoxSound

/-!
# Soundness of the mass-box search (paper v1n §5.6, Lemmas D2-rules and D2-tree)

`Y` is a real matrix whose rows have `ℓ¹` norm `N = 2²³` (the frame scaled by `N/2`), `M Y r A` the mass
of row `r` on the column set `A` (a 4-bit mask).  `Inv Y l`: the box `l` bounds the masses from below
and is nonnegative.  Every step of `MassBox.visit` keeps `Inv` (or proves that no `Y` exists), and a
closed search gives `1600 |det Y| > θ p N⁴`.
-/

open Finset

namespace MassBox

variable (Y : Matrix (Fin 4) (Fin 4) ℝ)

/-- The mass of row `r` on the columns of the mask `A`. -/
noncomputable def M (r : Fin 4) (A : ℕ) : ℝ := ∑ j : Fin 4, if A.testBit j then |Y r j| else 0

/-- The mass at a box index `i = 16 r + A`. -/
noncomputable def Mi (i : ℕ) : ℝ := M Y ⟨i / 16 % 4, Nat.mod_lt _ (by norm_num)⟩ (i % 16)

/-- Rows of norm `N`. -/
def RowN : Prop := ∀ r, ∑ j, |Y r j| = (NN : ℝ)

/-- The invariant: valid nonnegative lower bounds. -/
def Inv (l : Array Int) : Prop := ∀ i < 64, 0 ≤ g l i ∧ (g l i : ℝ) ≤ Mi Y i

/-- Monotonicity of the bounds. -/
def Le (l l' : Array Int) : Prop := ∀ i, g l i ≤ g l' i

lemma Le.refl (l : Array Int) : Le l l := fun _ => le_rfl
lemma Le.trans {a b c : Array Int} (h1 : Le a b) (h2 : Le b c) : Le a c := fun i => (h1 i).trans (h2 i)

lemma g_set (l : Array Int) (i k : ℕ) (y : Int) :
    g (l.setIfInBounds i y) k = if i = k ∧ i < l.size then y else g l k := by
  unfold g
  by_cases h : i < l.size
  · by_cases hk : i = k
    · subst hk; simp [Array.getD, h]
    · simp only [hk, false_and, if_false, Array.getD, Array.size_setIfInBounds]
      split_ifs <;> simp_all [Array.getElem_setIfInBounds_ne]
  · simp [h, Array.setIfInBounds, Array.getD]

lemma le_raise (l : Array Int) (i : ℕ) (y : Int) : Le l (raise l i y) := by
  intro k; unfold raise; split_ifs with h
  · rw [g_set]; split_ifs with h'
    · rw [← h'.1]; exact h.le
    · exact le_rfl
  · exact le_rfl

lemma inv_raise {l : Array Int} (h : Inv Y l) {i : ℕ} (hi : i < 64) {y : Int} (hy : (y : ℝ) ≤ Mi Y i) :
    Inv Y (raise l i y) := by
  intro k hk
  unfold raise; split_ifs with hl
  · rw [g_set]; split_ifs with h'
    · obtain ⟨rfl, -⟩ := h'; exact ⟨(h i hi).1.trans hl.le, hy⟩
    · exact h k hk
  · exact h k hk

/-! ## Masses -/

theorem bits_compl : ∀ A < 16, ∀ j < 4, (15 - A).testBit j = !A.testBit j := by decide

theorem bits_union : ∀ A < 16, ∀ B < 16, A &&& B = 0 → ∀ j < 4,
    (A + B).testBit j = (A.testBit j || B.testBit j) := by decide

theorem bits_disj : ∀ A < 16, ∀ B < 16, A &&& B = 0 → ∀ j < 4, (A.testBit j && B.testBit j) = false := by
  decide

theorem bits_all : ∀ j < 4, (15 : ℕ).testBit j = true := by decide

lemma M_nonneg (r : Fin 4) (A : ℕ) : 0 ≤ M Y r A :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> simp

lemma M_all (hN : RowN Y) (r : Fin 4) : M Y r 15 = NN := by
  rw [M, ← hN r]; congr 1; ext j; rw [bits_all j j.2, if_pos rfl]

lemma M_compl (hN : RowN Y) (r : Fin 4) {A : ℕ} (hA : A < 16) : M Y r A + M Y r (15 - A) = NN := by
  rw [M, M, ← Finset.sum_add_distrib, ← hN r]; congr 1; ext j
  rw [bits_compl A hA j j.2]; cases A.testBit j <;> simp

lemma M_union (r : Fin 4) {A B : ℕ} (hA : A < 16) (hB : B < 16) (h : A &&& B = 0) :
    M Y r (A + B) = M Y r A + M Y r B := by
  rw [M, M, M, ← Finset.sum_add_distrib]; congr 1; ext j
  have hd := bits_disj A hA B hB h j j.2
  rw [bits_union A hA B hB h j j.2]; cases ha : A.testBit j <;> cases hb : B.testBit j <;> simp_all

lemma M_le (hN : RowN Y) (r : Fin 4) {A : ℕ} (hA : A < 16) : M Y r A ≤ NN := by
  have := M_compl Y hN r hA; linarith [M_nonneg Y r (15 - A)]

lemma Mi_row (r : Fin 4) {A : ℕ} (hA : A < 16) : Mi Y (16 * r + A) = M Y r A := by
  unfold Mi
  have h1 : (16 * (r : ℕ) + A) / 16 % 4 = r := by omega
  have h2 : (16 * (r : ℕ) + A) % 16 = A := by omega
  simp only [h1, h2]

variable {Y}

lemma lo_le {l : Array Int} (h : Inv Y l) (r : Fin 4) {A : ℕ} (hA : A < 16) :
    (g l (16 * r + A) : ℝ) ≤ M Y r A := by
  rw [← Mi_row Y r hA]; exact (h _ (by omega)).2

lemma inv_raise_row {l : Array Int} (h : Inv Y l) (r : Fin 4) {A : ℕ} (hA : A < 16) {y : Int}
    (hy : (y : ℝ) ≤ M Y r A) : Inv Y (raise l (16 * r + A) y) :=
  inv_raise Y h (by omega) (by rw [Mi_row Y r hA]; exact hy)

/-! ## Lemma D2-rules (1) -/

lemma singleStep_sound (hN : RowN Y) (r : Fin 4) {l0 : Array Int} (slack : Int)
    (H : ∀ i ∈ ([1, 2, 4, 8] : List ℕ), (NN : ℝ) - g l0 (16 * r + (15 - i)) - slack ≤ M Y r i) :
    ∀ (is : List ℕ), (∀ i ∈ is, i ∈ ([1, 2, 4, 8] : List ℕ)) → ∀ l, Inv Y l → Le l0 l →
      Inv Y (singleStep (16 * r) slack is l) ∧ Le l0 (singleStep (16 * r) slack is l)
  | [], _, l, h, hl => ⟨h, hl⟩
  | i :: is, hs, l, h, hl => by
    have hi := hs i (List.mem_cons_self ..)
    have hi16 : i < 16 := by simp at hi; omega
    have h15 : 15 - i < 16 := by omega
    refine singleStep_sound hN r slack H is (fun k hk => hs k (List.mem_cons_of_mem _ hk)) _
      (inv_raise_row h r hi16 ?_) (hl.trans (le_raise _ _ _))
    have := hl (16 * r + (15 - i))
    have h2 := H i hi
    push_cast
    have : ((g l0 (16 * r + (15 - i)) : ℤ) : ℝ) ≤ g l (16 * r + (15 - i)) := by exact_mod_cast this
    linarith

lemma pairsStep_sound (hN : RowN Y) (r : Fin 4) : ∀ (ps : List (ℕ × ℕ)),
    (∀ q ∈ ps, q.1 < 16 ∧ q.2 < 16 ∧ q.1 &&& q.2 = 0 ∧ q.1 + q.2 < 16) → ∀ l, Inv Y l →
      ∃ l', pairsStep (16 * r) ps l = some l' ∧ Inv Y l' ∧ Le l l'
  | [], _, l, h => ⟨l, rfl, h, Le.refl l⟩
  | (i, j) :: ps, hs, l, h => by
    obtain ⟨hi, hj, hij, hp⟩ := hs (i, j) (List.mem_cons_self ..)
    have hu := M_union Y r hi hj hij
    have hcp := M_compl Y hN r hp
    have hci := M_compl Y hN r hi
    have hcj := M_compl Y hN r hj
    simp only [pairsStep]
    set l1 := raise l (16 * r + (i + j)) (g l (16 * r + i) + g l (16 * r + j)) with hl1
    have h1 : Inv Y l1 := inv_raise_row h r hp (by push_cast; linarith [lo_le h r hi, lo_le h r hj])
    have hn : ¬ NN < g l1 (16 * r + (i + j)) + g l1 (16 * r + (15 - (i + j))) := by
      have a := lo_le h1 r hp; have b := lo_le h1 r (show 15 - (i + j) < 16 by omega)
      intro hc; have : ((NN : ℤ) : ℝ) < g l1 (16 * r + (i + j)) + g l1 (16 * r + (15 - (i + j))) := by
        exact_mod_cast hc
      linarith
    rw [if_neg hn]
    set l2 := raise l1 (16 * r + i) (g l1 (16 * r + (i + j)) + g l1 (16 * r + (15 - j)) - NN)
    have h2 : Inv Y l2 := inv_raise_row h1 r hi (by
      push_cast; linarith [lo_le h1 r hp, lo_le h1 r (show 15 - j < 16 by omega)])
    set l3 := raise l2 (16 * r + j) (g l2 (16 * r + (i + j)) + g l2 (16 * r + (15 - i)) - NN)
    have h3 : Inv Y l3 := inv_raise_row h2 r hj (by
      push_cast; linarith [lo_le h2 r hp, lo_le h2 r (show 15 - i < 16 by omega)])
    obtain ⟨l', e, h', hl'⟩ := pairsStep_sound hN r ps (fun q hq => hs q (List.mem_cons_of_mem _ hq)) l3 h3
    exact ⟨l', e, h', ((le_raise _ _ _).trans ((le_raise _ _ _).trans (le_raise _ _ _))).trans hl'⟩

lemma tripleStep_sound (r : Fin 4) (t : ℕ) (ht : t < 16) : ∀ (js : List ℕ),
    (∀ j ∈ js, j < 16 ∧ t - j < 16 ∧ j &&& (t - j) = 0 ∧ j + (t - j) = t) → ∀ l, Inv Y l →
      Inv Y (tripleStep (16 * r) t js l) ∧ Le l (tripleStep (16 * r) t js l)
  | [], _, l, h => ⟨h, Le.refl l⟩
  | j :: js, hs, l, h => by
    obtain ⟨hj, htj, hd, he⟩ := hs j (List.mem_cons_self ..)
    have hu := M_union Y r hj htj hd
    rw [he] at hu
    have h1 := inv_raise_row h r ht (y := g l (16 * r + j) + g l (16 * r + (t - j)))
      (by push_cast; linarith [lo_le h r hj, lo_le h r htj])
    obtain ⟨h', hl'⟩ := tripleStep_sound r t ht js (fun k hk => hs k (List.mem_cons_of_mem _ hk)) _ h1
    exact ⟨h', (le_raise _ _ _).trans hl'⟩

theorem triples_data : ∀ i ∈ ([1, 2, 4, 8] : List ℕ), 15 - i < 16 ∧ i < 16 ∧
    ∀ j ∈ ([1, 2, 4, 8] : List ℕ).filter (· != i),
      j < 16 ∧ (15 - i) - j < 16 ∧ j &&& ((15 - i) - j) = 0 ∧ j + ((15 - i) - j) = 15 - i := by decide

lemma triplesStep_sound (hN : RowN Y) (r : Fin 4) : ∀ (is : List ℕ),
    (∀ i ∈ is, i ∈ ([1, 2, 4, 8] : List ℕ)) → ∀ l, Inv Y l →
      ∃ l', triplesStep (16 * r) is l = some l' ∧ Inv Y l' ∧ Le l l'
  | [], _, l, h => ⟨l, rfl, h, Le.refl l⟩
  | i :: is, hs, l, h => by
    obtain ⟨ht, hi, hjs⟩ := triples_data i (hs i (List.mem_cons_self ..))
    obtain ⟨h1, hl1⟩ := tripleStep_sound r (15 - i) ht _ hjs l h
    simp only [triplesStep]
    have hn : ¬ NN < g (tripleStep (16 * r) (15 - i) (([1, 2, 4, 8] : List ℕ).filter (· != i)) l) (16 * r + (15 - i)) +
        g (tripleStep (16 * r) (15 - i) (([1, 2, 4, 8] : List ℕ).filter (· != i)) l) (16 * r + i) := by
      have a := lo_le h1 r ht; have b := lo_le h1 r hi
      have c := M_compl Y hN r hi
      intro hc
      have hc' : ((NN : ℤ) : ℝ) < (g (tripleStep (16 * r) (15 - i) (([1, 2, 4, 8] : List ℕ).filter (· != i)) l)
          (16 * r + (15 - i)) : ℝ) + g (tripleStep (16 * r) (15 - i) (([1, 2, 4, 8] : List ℕ).filter (· != i)) l)
          (16 * r + i) := by exact_mod_cast hc
      linarith
    rw [if_neg hn]
    obtain ⟨l', e, h', hl'⟩ := triplesStep_sound hN r is (fun k hk => hs k (List.mem_cons_of_mem _ hk)) _ h1
    exact ⟨l', e, h', hl1.trans hl'⟩

theorem pairs_data : ∀ q ∈ ([(1, 2), (1, 4), (1, 8), (2, 4), (2, 8), (4, 8)] : List (ℕ × ℕ)),
    q.1 < 16 ∧ q.2 < 16 ∧ q.1 &&& q.2 = 0 ∧ q.1 + q.2 < 16 := by decide

lemma M_singles (hN : RowN Y) (r : Fin 4) : M Y r 1 + M Y r 2 + M Y r 4 + M Y r 8 = NN := by
  have a := M_union Y r (A := 1) (B := 2) (by norm_num) (by norm_num) (by decide)
  have b := M_union Y r (A := 3) (B := 4) (by norm_num) (by norm_num) (by decide)
  have c := M_union Y r (A := 7) (B := 8) (by norm_num) (by norm_num) (by decide)
  have d := M_all Y hN r
  norm_num at a b c
  linarith

/-- **Lemma D2-rules (1)** for one row: `tightenRow` never fails at a valid box and keeps it valid. -/
theorem tightenRow_sound (hN : RowN Y) (r : Fin 4) {l : Array Int} (h : Inv Y l) :
    ∃ l', tightenRow l (16 * r) = some l' ∧ Inv Y l' ∧ Le l l' := by
  have hs := M_singles hN r
  have c1 := M_compl Y hN r (A := 1) (by norm_num)
  have c2 := M_compl Y hN r (A := 2) (by norm_num)
  have c4 := M_compl Y hN r (A := 4) (by norm_num)
  have c8 := M_compl Y hN r (A := 8) (by norm_num)
  norm_num at c1 c2 c4 c8
  have l14 := lo_le h r (A := 14) (by norm_num)
  have l13 := lo_le h r (A := 13) (by norm_num)
  have l11 := lo_le h r (A := 11) (by norm_num)
  have l7 := lo_le h r (A := 7) (by norm_num)
  unfold tightenRow
  set slack := 3 * NN - g l (16 * r + 14) - g l (16 * r + 13) - g l (16 * r + 11) - g l (16 * r + 7)
  have hsl : (slack : ℝ) = 3 * NN - g l (16 * r + 14) - g l (16 * r + 13) - g l (16 * r + 11) -
      g l (16 * r + 7) := by simp [slack]
  have hn : ¬ slack < 0 := by
    intro hc; have : (slack : ℝ) < 0 := by exact_mod_cast hc
    linarith
  rw [if_neg hn]
  have H : ∀ i ∈ ([1, 2, 4, 8] : List ℕ), (NN : ℝ) - g l (16 * r + (15 - i)) - slack ≤ M Y r i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> norm_num <;> linarith
  obtain ⟨h1, hl1⟩ := singleStep_sound hN r slack H [1, 2, 4, 8] (fun i hi => hi) l h (Le.refl l)
  obtain ⟨l2, e2, h2, hl2⟩ := pairsStep_sound hN r _ pairs_data _ h1
  rw [e2]
  obtain ⟨l3, e3, h3, hl3⟩ := triplesStep_sound hN r [1, 2, 4, 8] (fun i hi => hi) _ h2
  exact ⟨l3, e3, h3, (hl1.trans hl2).trans hl3⟩

theorem tightenAll_sound (hN : RowN Y) {l : Array Int} (h : Inv Y l) :
    ∃ l', tightenAll l = some l' ∧ Inv Y l' ∧ Le l l' := by
  obtain ⟨l1, e1, h1, m1⟩ := tightenRow_sound hN 0 h
  obtain ⟨l2, e2, h2, m2⟩ := tightenRow_sound hN 1 h1
  obtain ⟨l3, e3, h3, m3⟩ := tightenRow_sound hN 2 h2
  obtain ⟨l4, e4, h4, m4⟩ := tightenRow_sound hN 3 h3
  refine ⟨l4, ?_, h4, ((m1.trans m2).trans m3).trans m4⟩
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one] at e1 e2 e3 e4
  have e3' : tightenRow l2 32 = some l3 := e3
  have e4' : tightenRow l3 48 = some l4 := e4
  simp [tightenAll, e1, e2, e3', e4']

/-! ## The identity (D2-sigma) -/

/-- Sign pattern: bit `j` of `signs r` set iff `ε_rj = -1`. -/
def SignOK (signs : List ℕ) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ r j : Fin 4, if (signs.getD r 0).testBit j then Y r j ≤ 0 else 0 ≤ Y r j

/-- Rows vanish outside their supports. -/
def SuppOK (support : List ℕ) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ r j : Fin 4, (support.getD r 0).testBit j = false → Y r j = 0

/-- The test `c` (scaled: `‖cY‖₁ ≥ p N`). -/
def Passes (idx : ℤ) (c : List ℤ) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (idx : ℝ) * NN ≤ ∑ j : Fin 4, |∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j|

/-- `σ_j` of a mask. -/
noncomputable def sgn (σ : ℕ) (j : Fin 4) : ℝ := if σ.testBit j then -1 else 1

lemma term (c : ℤ) (y : ℝ) (sg sp σb : Bool) (hsg : if sg then y ≤ 0 else 0 ≤ y) (hsp : sp = false → y = 0) :
    (c : ℝ) * ((if σb then -1 else 1) * y) =
      |(c : ℝ)| * |y| - 2 * (if ((σb ^^ sg ^^ decide (c < 0)) && sp) then |(c : ℝ)| * |y| else 0) := by
  cases sp
  · simp [hsp rfl]
  rcases lt_or_ge c 0 with hc | hc
  · have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
    rw [abs_of_neg hc']
    cases sg <;> simp only [if_true, if_false, Bool.false_eq_true] at hsg <;> cases σb <;>
      simp [hc, abs_of_nonneg, abs_of_nonpos, hsg] <;> ring
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    rw [abs_of_nonneg hc']
    cases sg <;> simp only [if_true, if_false, Bool.false_eq_true] at hsg <;> cases σb <;>
      simp [not_lt.mpr hc, abs_of_nonneg, abs_of_nonpos, hsg] <;> ring

lemma bit_opp (s sp : ℕ) (c : ℤ) (σ : ℕ) (j : Fin 4) :
    (oppMask s sp c σ).testBit j = ((σ.testBit j ^^ s.testBit j ^^ decide (c < 0)) && sp.testBit j) := by
  unfold oppMask
  rw [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_xor]
  congr 2
  split_ifs with h
  · simp [h, bits_all j j.2]
  · simp [h]

variable (Y) in
/-- (D2-sigma): `σ · (cY) = N ‖c‖ - 2 Σ_r |c_r| M_r(A_r(c, σ) ∩ S_r)`. -/
theorem sigma_id (hN : RowN Y) (signs support : List ℕ) (hs : SignOK signs Y) (hp : SuppOK support Y)
    (c : List ℤ) (σ : ℕ) :
    ∑ j : Fin 4, sgn σ j * ∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j =
      ∑ r : Fin 4, |(c.getD r 0 : ℝ)| * NN -
        2 * ∑ r : Fin 4, |(c.getD r 0 : ℝ)| * M Y r (oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) σ) := by
  have key : ∀ r j : Fin 4, (c.getD r 0 : ℝ) * (sgn σ j * Y r j) = |(c.getD r 0 : ℝ)| * |Y r j| - 2 *
      (if (oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) σ).testBit j then
        |(c.getD r 0 : ℝ)| * |Y r j| else 0) := by
    intro r j
    rw [bit_opp, sgn]
    exact term _ _ _ _ _ (hs r j) (hp r j)
  calc ∑ j : Fin 4, sgn σ j * ∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j
      = ∑ r : Fin 4, ∑ j : Fin 4, (c.getD r 0 : ℝ) * (sgn σ j * Y r j) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ r : Fin 4, ∑ j : Fin 4, (|(c.getD r 0 : ℝ)| * |Y r j| - 2 *
      (if (oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) σ).testBit j then
        |(c.getD r 0 : ℝ)| * |Y r j| else 0)) := by simp only [key]
    _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hN r, M, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

theorem mask_exists : ∀ b : Fin 4 → Bool, ∃ σ < 16, ∀ j : Fin 4, σ.testBit j = b j := by decide

variable (Y) in
/-- Lemma D2-budget in the form used by the rules: some `σ` has `Σ_r |c_r| M_r(A_r) ≤ N(‖c‖ - p)/2`. -/
theorem exists_sigma (hN : RowN Y) (signs support : List ℕ) (hs : SignOK signs Y) (hp : SuppOK support Y)
    (idx : ℤ) (c : List ℤ) (ht : Passes idx c Y) : ∃ σ < 16,
      2 * ∑ r : Fin 4, |(c.getD r 0 : ℝ)| * M Y r (oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) σ) ≤
        ∑ r : Fin 4, |(c.getD r 0 : ℝ)| * NN - idx * NN := by
  obtain ⟨σ, hσ, hb⟩ := mask_exists fun j => decide (∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j < 0)
  refine ⟨σ, hσ, ?_⟩
  have h := sigma_id Y hN signs support hs hp c σ
  have : ∑ j : Fin 4, sgn σ j * ∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j =
      ∑ j : Fin 4, |∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sgn, hb j]
    by_cases hneg : ∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j < 0
    · rw [decide_eq_true hneg, if_pos rfl, abs_of_neg hneg]; ring
    · rw [decide_eq_false hneg]
      simp only [Bool.false_eq_true, if_false, one_mul]
      rw [abs_of_nonneg (not_lt.mp hneg)]
  unfold Passes at ht
  linarith

/-! ## Lemma D2-rules (2): the scan over the choices -/

section scan
variable (w : List ℤ) (b : ℤ) (l : Array ℤ)

/-- The slack of a choice. -/
def slk (ch : List ℕ) : ℤ := b - dotI w (ch.map (g l))

lemma scan_nz : ∀ (chs : List (List ℕ)) (s : Scan), (∀ a v, s = .one a v → False) → s ≠ .zero →
    scan w b l chs s = .many
  | [], s, h1, h2 => by cases s <;> simp_all [scan]
  | ch :: chs, s, h1, h2 => by
    simp only [scan]
    split_ifs
    · exact scan_nz chs s h1 h2
    · cases s <;> simp_all

lemma scan_one_of : ∀ (chs : List (List ℕ)) (a : List ℕ) (v : ℤ) ch left,
    scan w b l chs (.one a v) = .one ch left → ch = a ∧ left = v ∧ ∀ c ∈ chs, slk w b l c < 0
  | [], a, v, ch, left, h => by simp only [scan, Scan.one.injEq] at h; exact ⟨h.1.symm, h.2.symm, by simp⟩
  | c :: chs, a, v, ch, left, h => by
    simp only [scan] at h
    split_ifs at h with hc
    · obtain ⟨h1, h2, h3⟩ := scan_one_of chs a v ch left h
      exact ⟨h1, h2, by
        intro c' hc'; rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hc
        · exact h3 c' hc'⟩

lemma scan_one_nz : ∀ (chs : List (List ℕ)) (a : List ℕ) (v : ℤ), scan w b l chs (.one a v) ≠ .zero
  | [], a, v => by simp [scan]
  | c :: chs, a, v => by
    simp only [scan]
    split_ifs
    · exact scan_one_nz chs a v
    · simp

lemma scan_zero : ∀ (chs : List (List ℕ)) (s : Scan), scan w b l chs s = .zero →
    s = .zero ∧ ∀ c ∈ chs, slk w b l c < 0
  | [], s, h => by simp only [scan] at h; exact ⟨h, by simp⟩
  | c :: chs, s, h => by
    simp only [scan] at h
    split_ifs at h with hc
    · obtain ⟨h1, h2⟩ := scan_zero chs s h
      exact ⟨h1, by
        intro c' hc'; rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hc
        · exact h2 c' hc'⟩
    · cases s <;> dsimp only at h <;>
        first | exact absurd h (scan_one_nz w b l chs _ _) | cases h

lemma scan_one : ∀ (chs : List (List ℕ)) ch left, scan w b l chs .zero = .one ch left →
    left = slk w b l ch ∧ ∀ c ∈ chs, 0 ≤ slk w b l c → c = ch
  | [], ch, left, h => by simp [scan] at h
  | c :: chs, ch, left, h => by
    simp only [scan] at h
    split_ifs at h with hc
    · obtain ⟨h1, h2⟩ := scan_one chs ch left h
      exact ⟨h1, by
        intro c' hc' h0; rcases List.mem_cons.mp hc' with rfl | hc'
        · exact absurd h0 (not_le.mpr hc)
        · exact h2 c' hc' h0⟩
    · obtain ⟨h1, h2, h3⟩ := scan_one_of w b l chs c _ ch left h
      subst h1; refine ⟨by rw [h2]; rfl, ?_⟩
      intro c' hc' h0; rcases List.mem_cons.mp hc' with rfl | hc'
      · rfl
      · exact absurd h0 (not_le.mpr (h3 c' hc'))

end scan

theorem xor15 : ∀ i < 64, (i ^^^ 15) / 16 % 4 = i / 16 % 4 ∧ (i ^^^ 15) % 16 = 15 - i % 16 ∧ i ^^^ 15 < 64 ∧
    i % 16 < 16 := by decide

lemma Mi_xor (hN : RowN Y) {i : ℕ} (hi : i < 64) : Mi Y (i ^^^ 15) = NN - Mi Y i := by
  obtain ⟨h1, h2, -, h4⟩ := xor15 i hi
  have hr : (⟨(i ^^^ 15) / 16 % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = ⟨i / 16 % 4, Nat.mod_lt _ (by norm_num)⟩ :=
    Fin.ext h1
  have := M_compl Y hN ⟨i / 16 % 4, Nat.mod_lt _ (by norm_num)⟩ h4
  unfold Mi; rw [hr, h2]; linarith

lemma ceil_ge (left w : ℤ) (hw : 0 < w) : left ≤ w * ((left + w - 1) / w) := by
  have h1 := Int.lt_ediv_add_one_mul_self (left + w - 1) hw
  linarith

lemma inv_set {l : Array Int} (h : Inv Y l) {i : ℕ} {y : Int} (hy0 : 0 ≤ y) (hy : (y : ℝ) ≤ Mi Y i) :
    Inv Y (l.setIfInBounds i y) := by
  intro k hk; rw [g_set]; split_ifs with h'
  · obtain ⟨rfl, -⟩ := h'; exact ⟨hy0, hy⟩
  · exact h k hk

lemma le_set {l : Array Int} {i : ℕ} {y : Int} (hy : g l i ≤ y) : Le l (l.setIfInBounds i y) := by
  intro k; rw [g_set]; split_ifs with h'
  · rw [← h'.1]; exact hy
  · exact le_rfl

/-- The last part of Lemma D2-rules (2). -/
lemma raiseOne_sound (hN : RowN Y) (l0 : Array Int) (left : ℤ) : ∀ (ws : List ℤ) (is : List ℕ),
    (∀ w i, (w, i) ∈ ws.zip is → w = 0 ∨ (0 < w ∧ i < 64 ∧ (w : ℝ) * (Mi Y i - g l0 i) ≤ left)) →
    ∀ l ch, Inv Y l → Le l0 l →
      Inv Y (raiseOne left ws is (l, ch)).1 ∧ Le l0 (raiseOne left ws is (l, ch)).1
  | [], _, _, l, ch, h, hl => by simp [raiseOne]; exact ⟨h, hl⟩
  | _ :: _, [], _, l, ch, h, hl => by simp [raiseOne]; exact ⟨h, hl⟩
  | w :: ws, i :: is, H, l, ch, h, hl => by
    have H' : ∀ w i, (w, i) ∈ ws.zip is → _ := fun w' i' hm => H w' i' (by simp [hm])
    simp only [raiseOne]
    split_ifs with hw hlt
    · exact raiseOne_sound hN l0 left ws is H' l ch h hl
    · rcases H w i (by simp) with h0 | ⟨hw0, hi, hle⟩
      · exact absurd h0 hw
      refine raiseOne_sound hN l0 left ws is H' _ true ?_ (hl.trans (le_set hlt.le))
      refine inv_set h ((h _ (xor15 i hi).2.2.1).1.trans hlt.le) ?_
      rw [Mi_xor hN hi]
      have hc := ceil_ge left w hw0
      have hc' : (left : ℝ) ≤ w * (((left + w - 1) / w : ℤ) : ℝ) := by exact_mod_cast hc
      have hw' : (0 : ℝ) < w := by exact_mod_cast hw0
      have hq : Mi Y i - g l0 i ≤ (((left + w - 1) / w : ℤ) : ℝ) := by
        by_contra hq; have hq := not_le.mp hq; nlinarith
      have := hl i
      have : ((g l0 i : ℤ) : ℝ) ≤ g l i := by exact_mod_cast this
      push_cast; linarith
    · exact raiseOne_sound hN l0 left ws is H' l ch h hl

lemma iabs_cast (x : ℤ) : ((iabs x : ℤ) : ℝ) = |(x : ℝ)| := by
  unfold iabs; split_ifs with h
  · have : (x : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg this]; push_cast; ring
  · have : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.mp h
    rw [abs_of_nonneg this]

lemma M_supp (hN : RowN Y) {support : List ℕ} (hp : SuppOK support Y) (r : Fin 4) :
    M Y r (support.getD r 0) = NN := by
  rw [M, ← hN r]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hb : (support.getD r 0).testBit j
  · simp [hp r j hb]
  · simp

lemma NN_half (k : ℤ) : NN * k / 2 = 4194304 * k := by unfold NN; omega

theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl

/-- **Lemma D2-rules (2)** for a test `c ∈ p Γ`: `ruleStep` never discards a box holding `Y`, and keeps it
valid. -/
theorem ruleStep_sound (hN : RowN Y) {signs support : List ℕ} (hs : SignOK signs Y) (hp : SuppOK support Y)
    (hsp : ∀ r < 4, support.getD r 0 < 16) {idx : ℤ} {c : List ℤ} (hc : c.length = 4) (ht : Passes idx c Y)
    {l : Array Int} (h : Inv Y l) (bb : Bool) :
    ∃ s', ruleStep (mkRule idx signs support c) (l, bb) = some s' ∧ Inv Y s'.1 ∧ Le l s'.1 := by
  obtain ⟨σ, hσ, hle⟩ := exists_sigma Y hN signs support hs hp idx c ht
  set o : ℕ → ℕ := fun r => oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) σ with ho_def
  have ho : ∀ r < 4, o r < 16 := fun r hr => lt_of_le_of_lt Nat.and_le_right (hsp r hr)
  set R := mkRule idx signs support c with hR
  set ch := (List.range 4).map fun r => 16 * r + o r with hch
  obtain ⟨a, b, d, e, rfl⟩ : ∃ a b d e, c = [a, b, d, e] := by
    match c, hc with | [a, b, d, e], _ => exact ⟨a, b, d, e, rfl⟩
  have hw : R.w = [iabs a, iabs b, iabs d, iabs e] := rfl
  have hsum : ∀ f : ℤ → ℝ, ∑ r : Fin 4, f (([a, b, d, e] : List ℤ).getD r 0) = f a + f b + f d + f e := by
    intro f; simp [Fin.sum_univ_four]
  have hbud : (R.budget : ℝ) * 2 = (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)| + |(e : ℝ)|) * NN - idx * NN := by
    have : R.budget = NN * ([iabs a, iabs b, iabs d, iabs e].foldl (· + ·) 0 - idx) / 2 := rfl
    rw [this, NN_half]; simp only [List.foldl_cons, List.foldl_nil, zero_add]
    push_cast [iabs_cast]; unfold NN; push_cast; ring
  -- the true choice and its masses
  have hMs : ∀ r : Fin 4, (g l (16 * r + o r) : ℝ) ≤ M Y r (o r) := fun r => lo_le h r (ho r r.2)
  have hle' : 2 * (|(a : ℝ)| * M Y 0 (o 0) + |(b : ℝ)| * M Y 1 (o 1) + |(d : ℝ)| * M Y 2 (o 2) +
      |(e : ℝ)| * M Y 3 (o 3)) ≤ (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)| + |(e : ℝ)|) * NN - idx * NN := by
    simpa [Fin.sum_univ_four, ho_def, add_mul] using hle
  have hdot : ((dotI R.w (ch.map (g l)) : ℤ) : ℝ) = |(a : ℝ)| * g l (16 * 0 + o 0) + |(b : ℝ)| * g l (16 * 1 + o 1) +
      |(d : ℝ)| * g l (16 * 2 + o 2) + |(e : ℝ)| * g l (16 * 3 + o 3) := by
    rw [hw, hch, range4]; simp only [List.map_cons, List.map_nil, dotI]; push_cast [iabs_cast]; ring
  have m0 := hMs 0; have m1 := hMs 1; have m2 := hMs 2; have m3 := hMs 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at m0 m1 m2
  have m3' : (g l (16 * 3 + o 3) : ℝ) ≤ M Y 3 (o 3) := m3
  have a0 := abs_nonneg (a : ℝ); have b0 := abs_nonneg (b : ℝ)
  have d0 := abs_nonneg (d : ℝ); have e0 := abs_nonneg (e : ℝ)
  have t0 := mul_le_mul_of_nonneg_left m0 a0; have t1 := mul_le_mul_of_nonneg_left m1 b0
  have t2 := mul_le_mul_of_nonneg_left m2 d0; have t3 := mul_le_mul_of_nonneg_left m3' e0
  have hslk : (0 : ℝ) ≤ ((slk R.w R.budget l ch : ℤ) : ℝ) := by
    simp only [slk]; push_cast; rw [hdot]; simp only [mul_zero, zero_add, mul_one] at t0 ⊢; nlinarith
  have hmem : ch ∈ R.choices := by
    refine List.mem_map.mpr ⟨σ, List.mem_filter.mpr ⟨List.mem_range.mpr hσ, ?_⟩, rfl⟩
    simp only [decide_eq_true_eq, range4, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, zero_add]
    have key : ∀ (r : Fin 4) (x : ℤ), x = ([a, b, d, e] : List ℤ).getD r 0 →
        (((if oppMask (signs.getD r 0) (support.getD r 0) x σ = support.getD r 0 then
          ([iabs a, iabs b, iabs d, iabs e] : List ℤ).getD r 0 * NN else 0 : ℤ)) : ℝ) ≤ |(x : ℝ)| * M Y r (o r) := by
      intro r x hx
      split_ifs with he
      · have : o r = support.getD r 0 := by rw [ho_def]; simp only; rw [← hx]; exact he
        rw [this, M_supp hN hp r, hx]
        fin_cases r <;> simp [iabs_cast]
      · simp; exact mul_nonneg (abs_nonneg _) (M_nonneg Y r _)
    have k0 := key 0 a rfl; have k1 := key 1 b rfl; have k2 := key 2 d rfl; have k3 := key 3 e rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      List.getD_cons_zero, List.getD_cons_succ] at k0 k1 k2 k3 ⊢
    have k3' := k3
    rw [← @Int.cast_le ℝ, NN_half]
    push_cast [iabs_cast] at k0 k1 k2 k3' ⊢
    have hNN : (NN : ℝ) = 8388608 := by unfold NN; norm_num
    rw [hNN] at k0 k1 k2 k3' hle' ⊢
    have : ∀ r : Fin 4, o r = oppMask (signs.getD r 0) (support.getD r 0) (([a, b, d, e] : List ℤ).getD r 0) σ :=
      fun r => rfl
    linarith
  unfold ruleStep
  rcases hsc : scan R.w R.budget l R.choices .zero with _ | ⟨ch', left⟩ | _
  · exact absurd hslk (not_le.mpr (by exact_mod_cast (scan_zero _ _ _ _ _ hsc).2 ch hmem))
  · obtain ⟨hl1, hl2⟩ := scan_one _ _ _ _ _ _ hsc
    have hcc := hl2 ch hmem (by exact_mod_cast hslk)
    subst hcc
    refine ⟨_, rfl, raiseOne_sound hN l left _ _ ?_ l bb h (Le.refl l)⟩
    have hleft : (left : ℝ) = R.budget - ((dotI R.w (ch.map (g l)) : ℤ) : ℝ) := by
      rw [hl1, slk]; push_cast; ring
    rw [hdot] at hleft
    intro w i hwi
    rw [hw, hch, range4] at hwi
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hwi
    have mi : ∀ r : Fin 4, Mi Y (16 * r + o r) = M Y r (o r) := fun r => Mi_row Y r (ho r r.2)
    have i0 := mi 0; have i1 := mi 1; have i2 := mi 2; have i3 := mi 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at i0 i1 i2
    have i3' : Mi Y (16 * 3 + o 3) = M Y 3 (o 3) := i3
    rcases hwi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · refine (eq_or_ne _ 0).elim Or.inl fun h0 => Or.inr ?_
      refine ⟨lt_of_le_of_ne ?_ (Ne.symm h0), by have := ho 0; have := ho 1; have := ho 2; have := ho 3; omega, ?_⟩
      · unfold iabs; split_ifs <;> omega
      · simp only [mul_zero, zero_add, mul_one] at t0 hleft i0 ⊢
        rw [iabs_cast]
        first | rw [i0] | rw [i1] | rw [i2] | rw [i3']
        nlinarith
  · exact ⟨_, rfl, h, Le.refl l⟩

/-! ## Propagation -/

/-- The hypotheses on `Y` for a problem whose rules come from the tests `tests`. -/
structure Hyp (P : MProb) (tests : List (List ℤ)) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  rowN : RowN Y
  sign : SignOK P.signs Y
  supp : SuppOK P.support Y
  supp16 : ∀ r < 4, P.support.getD r 0 < 16
  signs16 : ∀ r < 4, P.signs.getD r 0 < 16
  norm : ∀ c ∈ tests, ∑ r : Fin 4, |(c.getD r 0 : ℝ)| ≤ P.maxNorm
  rules : P.rules = tests.map (mkRule P.idx P.signs P.support)
  len : ∀ c ∈ tests, c.length = 4
  pass : ∀ c ∈ tests, Passes P.idx c Y

lemma rulesStep_sound {P : MProb} {tests : List (List ℤ)} (H : Hyp P tests Y) :
    ∀ ts : List (List ℤ), (∀ c ∈ ts, c ∈ tests) → ∀ (l : Array Int) (bb : Bool), Inv Y l →
      ∃ s', rulesStep (ts.map (mkRule P.idx P.signs P.support)) (l, bb) = some s' ∧ Inv Y s'.1 ∧ Le l s'.1
  | [], _, l, bb, h => ⟨(l, bb), rfl, h, Le.refl l⟩
  | c :: ts, hts, l, bb, h => by
    have hc := hts c (List.mem_cons_self ..)
    obtain ⟨s1, e1, h1, m1⟩ := ruleStep_sound H.rowN H.sign H.supp H.supp16 (H.len c hc) (H.pass c hc) h bb
    obtain ⟨s2, e2, h2, m2⟩ := rulesStep_sound H ts (fun c' h' => hts c' (List.mem_cons_of_mem _ h')) s1.1 s1.2 h1
    refine ⟨s2, ?_, h2, m1.trans m2⟩
    simp only [List.map_cons, rulesStep, e1]
    exact e2

lemma propagate_sound {P : MProb} {tests : List (List ℤ)} (H : Hyp P tests Y) :
    ∀ (k : ℕ) (l : Array Int), Inv Y l → ∃ l', propagate P.rules k l = some l' ∧ Inv Y l'
  | 0, l, h => by
    obtain ⟨l', e, h', -⟩ := tightenAll_sound H.rowN h
    exact ⟨l', by simp [propagate, e], h'⟩
  | k + 1, l, h => by
    obtain ⟨l1, e1, h1, -⟩ := tightenAll_sound H.rowN h
    obtain ⟨s2, e2, h2, -⟩ := rulesStep_sound H tests (fun c hc => hc) l1 false h1
    rw [← H.rules] at e2
    simp only [propagate, e1, e2]
    split_ifs
    · exact propagate_sound H k s2.1 h2
    · exact ⟨s2.1, rfl, h2⟩

/-! ## Lemma D2-rules (3): the determinant -/

lemma M_single (r j : Fin 4) : M Y r (2 ^ (j : ℕ)) = |Y r j| := by
  rw [M]; simp only [Nat.testBit_two_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Fin.val_ne_of_ne (Ne.symm hk)]
  · simp

theorem idx_single : ∀ r < 4, ∀ j < 4, 16 * r + 2 ^ j < 64 ∧ 2 ^ j < 16 := by decide

/-- The interval of an entry. -/
lemma entry_iv (hN : RowN Y) {l : Array Int} (h : Inv Y l) (r j : Fin 4) :
    0 ≤ g l (16 * r + 2 ^ (j : ℕ)) ∧ (g l (16 * r + 2 ^ (j : ℕ)) : ℝ) ≤ |Y r j| ∧
      |Y r j| ≤ ((NN - g l ((16 * r + 2 ^ (j : ℕ)) ^^^ 15) : ℤ) : ℝ) := by
  obtain ⟨h1, h2⟩ := idx_single r r.2 j j.2
  have hu := (h _ (xor15 _ h1).2.2.1).2
  rw [Mi_xor hN h1, Mi_row Y r h2, M_single] at hu
  refine ⟨(h _ h1).1, ?_, ?_⟩
  · have := lo_le h r h2; rwa [M_single] at this
  · push_cast; linarith

theorem shift_bit : ∀ x < 16, ∀ y < 16, ∀ a < 4, ∀ b < 4,
    (((x >>> a) ^^^ (y >>> b)) &&& 1 = 1) = (x.testBit a != y.testBit b) := by decide

lemma signed_abs {signs : List ℕ} (hs : SignOK signs Y) (r j : Fin 4) :
    Y r j = if (signs.getD r 0).testBit j then -|Y r j| else |Y r j| := by
  have := hs r j; split_ifs at this ⊢
  · rw [abs_of_nonpos this]; ring
  · rw [abs_of_nonneg this]

lemma product_iv (hN : RowN Y) {signs : List ℕ} (hs : SignOK signs Y) (h16 : ∀ r < 4, signs.getD r 0 < 16)
    {l : Array Int} (h : Inv Y l) (r s a b : Fin 4) :
    ((product signs l r s a b).1 : ℝ) ≤ Y r a * Y s b ∧ Y r a * Y s b ≤ (product signs l r s a b).2 := by
  obtain ⟨u0, u1, u2⟩ := entry_iv hN h r a
  obtain ⟨v0, v1, v2⟩ := entry_iv hN h s b
  have u0' : (0 : ℝ) ≤ g l (16 * r + 2 ^ (a : ℕ)) := by exact_mod_cast u0
  have v0' : (0 : ℝ) ≤ g l (16 * s + 2 ^ (b : ℕ)) := by exact_mod_cast v0
  have lo := mul_le_mul u1 v1 v0' (abs_nonneg _)
  have hi := mul_le_mul u2 v2 (abs_nonneg _) (u0'.trans (u1.trans u2))
  unfold product
  dsimp only
  have hsb := shift_bit _ (h16 r r.2) _ (h16 s s.2) _ a.2 _ b.2
  rw [signed_abs hs r a, signed_abs hs s b]
  push_cast at hi ⊢
  split_ifs with hbit hA hB hB <;> rw [hsb] at hbit <;> simp_all <;> constructor <;> nlinarith

lemma minor_iv (hN : RowN Y) {signs : List ℕ} (hs : SignOK signs Y) (h16 : ∀ r < 4, signs.getD r 0 < 16)
    {l : Array Int} (h : Inv Y l) (r s i j : Fin 4) :
    ((minorIv signs l r s i j).1 : ℝ) ≤ Y r i * Y s j - Y r j * Y s i ∧
      Y r i * Y s j - Y r j * Y s i ≤ (minorIv signs l r s i j).2 := by
  obtain ⟨a1, a2⟩ := product_iv hN hs h16 h r s i j
  obtain ⟨b1, b2⟩ := product_iv hN hs h16 h r s j i
  unfold minorIv; push_cast; constructor <;> linarith

lemma mul_iv {x y : ℝ} {a1 a2 b1 b2 : ℤ} (hx1 : (a1 : ℝ) ≤ x) (hx2 : x ≤ a2) (hy1 : (b1 : ℝ) ≤ y) (hy2 : y ≤ b2) :
    ((min4 (a1 * b1) (a2 * b2) (a1 * b2) (a2 * b1) : ℤ) : ℝ) ≤ x * y ∧
      x * y ≤ ((max4 (a1 * b1) (a2 * b2) (a1 * b2) (a2 * b1) : ℤ) : ℝ) := by
  unfold min4 max4; push_cast
  have e1 : min ((a1 : ℝ) * y) (a2 * y) ≤ x * y := by
    rcases le_total 0 y with hy | hy
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have e2 : x * y ≤ max ((a1 : ℝ) * y) (a2 * y) := by
    rcases le_total 0 y with hy | hy
    · exact (by nlinarith : x * y ≤ a2 * y).trans (le_max_right _ _)
    · exact (by nlinarith : x * y ≤ a1 * y).trans (le_max_left _ _)
  have f1 : ∀ a : ℝ, min (a * b1) (a * b2) ≤ a * y ∧ a * y ≤ max (a * b1) (a * b2) := by
    intro a; rcases le_total 0 a with ha | ha
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : a * y ≤ a * b2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : a * y ≤ a * b1).trans (le_max_left _ _)⟩
  obtain ⟨f11, f12⟩ := f1 a1; obtain ⟨f21, f22⟩ := f1 a2
  set m := min (min ((a1 : ℝ) * b1) (a2 * b2)) (min ((a1 : ℝ) * b2) (a2 * b1))
  set M' := max (max ((a1 : ℝ) * b1) (a2 * b2)) (max ((a1 : ℝ) * b2) (a2 * b1))
  have m1 : m ≤ a1 * b1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ a2 * b2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ a1 * b2 := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : m ≤ a2 * b1 := (min_le_right _ _).trans (min_le_right _ _)
  have M1 : (a1 : ℝ) * b1 ≤ M' := (le_max_left _ _).trans (le_max_left _ _)
  have M2 : (a2 : ℝ) * b2 ≤ M' := (le_max_right _ _).trans (le_max_left _ _)
  have M3 : (a1 : ℝ) * b2 ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have M4 : (a2 : ℝ) * b1 ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · exact le_trans (le_min ((le_min m1 m3).trans f11) ((le_min m4 m2).trans f21)) e1
  · exact le_trans e2 (max_le (f12.trans (max_le M1 M3)) (f22.trans (max_le M4 M2)))

/-- The Laplace expansion along rows `1, 2`. -/
lemma det_laplace : BoxSearch.det4 Y =
    (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) * (Y 2 2 * Y 3 3 - Y 2 3 * Y 3 2)
    - (Y 0 0 * Y 1 2 - Y 0 2 * Y 1 0) * (Y 2 1 * Y 3 3 - Y 2 3 * Y 3 1)
    + (Y 0 0 * Y 1 3 - Y 0 3 * Y 1 0) * (Y 2 1 * Y 3 2 - Y 2 2 * Y 3 1)
    + (Y 0 1 * Y 1 2 - Y 0 2 * Y 1 1) * (Y 2 0 * Y 3 3 - Y 2 3 * Y 3 0)
    - (Y 0 1 * Y 1 3 - Y 0 3 * Y 1 1) * (Y 2 0 * Y 3 2 - Y 2 2 * Y 3 0)
    + (Y 0 2 * Y 1 3 - Y 0 3 * Y 1 2) * (Y 2 0 * Y 3 1 - Y 2 1 * Y 3 0) := by
  unfold BoxSearch.det4; ring

/-- **Lemma D2-rules (3)**: `detIv` encloses `det Y`. -/
theorem detIv_sound (hN : RowN Y) {signs : List ℕ} (hs : SignOK signs Y) (h16 : ∀ r < 4, signs.getD r 0 < 16)
    {l : Array Int} (h : Inv Y l) :
    ((detIv signs l).1 : ℝ) ≤ Y.det ∧ Y.det ≤ (detIv signs l).2 := by
  rw [← BoxSearch.det4_eq, det_laplace]
  have T : ∀ i j k m : Fin 4, _ := fun i j k m =>
    let a := minor_iv hN hs h16 h 0 1 i j
    let b := minor_iv hN hs h16 h 2 3 k m
    mul_iv a.1 a.2 b.1 b.2
  have p1 := T 0 1 2 3; have p2 := T 0 2 1 3; have p3 := T 0 3 1 2
  have p4 := T 1 2 0 3; have p5 := T 1 3 0 2; have p6 := T 2 3 0 1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl] at p1 p2 p3 p4 p5 p6
  simp only [detIv, laplacePairs, List.foldl_cons, List.foldl_nil]
  push_cast
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2]

/-! ## Lemma D2-rules (4) -/

lemma sum_range4 (f : ℕ → ℤ) : (((List.range 4).map f).foldl (· + ·) 0 : ℤ) = ∑ r : Fin 4, f r := by
  simp [range4, Fin.sum_univ_four]

theorem and_bit : ∀ x < 16, ∀ j < 4, (x &&& 2 ^ j = 0) = (x.testBit j = false) := by decide

lemma col_bound (hN : RowN Y) {signs : List ℕ} (hs : SignOK signs Y) (h16 : ∀ r < 4, signs.getD r 0 < 16)
    {l : Array Int} (h : Inv Y l)
    (hw : ∀ r j : Fin 4, NN - g l (16 * r + 2 ^ (j : ℕ)) - g l ((16 * r + 2 ^ (j : ℕ)) ^^^ 15) ≤ 1)
    (c : List ℤ) (j : Fin 4) :
    |∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j| ≤
      |((((List.range 4).map fun r => (if (signs.getD r 0) &&& 2 ^ (j : ℕ) = 0 then c.getD r 0 else
        -c.getD r 0) * g l (16 * r + 2 ^ (j : ℕ))).foldl (· + ·) 0 : ℤ) : ℝ)| +
        ∑ r : Fin 4, |(c.getD r 0 : ℝ)| := by
  rw [sum_range4, Int.cast_sum]
  set e : Fin 4 → ℝ := fun r => (((if (signs.getD r 0) &&& 2 ^ (j : ℕ) = 0 then c.getD r 0 else
        -c.getD r 0) * g l (16 * r + 2 ^ (j : ℕ)) : ℤ) : ℝ)
  have he : ∀ r : Fin 4, |(c.getD r 0 : ℝ) * Y r j - e r| ≤ |(c.getD r 0 : ℝ)| := by
    intro r
    obtain ⟨-, u1, u2⟩ := entry_iv hN h r j
    have w := hw r j
    have w' : ((NN - g l (16 * r + 2 ^ (j : ℕ)) - g l ((16 * r + 2 ^ (j : ℕ)) ^^^ 15) : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast w
    push_cast at w' u2
    have hY : |Y r j| - g l (16 * r + 2 ^ (j : ℕ)) ≤ 1 := by linarith
    have hY0 : 0 ≤ |Y r j| - g l (16 * r + 2 ^ (j : ℕ)) := by linarith
    have hab : |(|Y r j| - g l (16 * r + 2 ^ (j : ℕ)))| ≤ 1 := by rw [abs_of_nonneg hY0]; exact hY
    simp only [e]
    have hab2 := and_bit _ (h16 r r.2) _ j.2
    rw [signed_abs hs r j]
    by_cases hb : (signs.getD r 0).testBit j = true
    · have hz : ¬ (signs.getD r 0 &&& 2 ^ (j : ℕ) = 0) := by rw [hab2, hb]; simp
      rw [if_pos hb, if_neg hz]; push_cast
      calc |(c.getD r 0 : ℝ) * -|Y r j| - -(c.getD r 0 : ℝ) * g l (16 * r + 2 ^ (j : ℕ))|
          = |(c.getD r 0 : ℝ)| * |(|Y r j| - g l (16 * r + 2 ^ (j : ℕ)))| := by
            rw [← abs_mul, ← abs_neg]; ring_nf
        _ ≤ |(c.getD r 0 : ℝ)| * 1 := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
        _ = _ := mul_one _
    · have hz : signs.getD r 0 &&& 2 ^ (j : ℕ) = 0 := by rw [hab2]; simpa using hb
      rw [if_neg hb, if_pos hz]; push_cast
      calc |(c.getD r 0 : ℝ) * |Y r j| - (c.getD r 0 : ℝ) * g l (16 * r + 2 ^ (j : ℕ))|
          = |(c.getD r 0 : ℝ)| * |(|Y r j| - g l (16 * r + 2 ^ (j : ℕ)))| := by rw [← abs_mul]; ring_nf
        _ ≤ |(c.getD r 0 : ℝ)| * 1 := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
        _ = _ := mul_one _
  have : ∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j = ∑ r : Fin 4, e r + ∑ r : Fin 4, ((c.getD r 0 : ℝ) * Y r j - e r) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [this]
  calc |∑ r : Fin 4, e r + ∑ r : Fin 4, ((c.getD r 0 : ℝ) * Y r j - e r)|
      ≤ |∑ r : Fin 4, e r| + |∑ r : Fin 4, ((c.getD r 0 : ℝ) * Y r j - e r)| := abs_add_le _ _
    _ ≤ |∑ r : Fin 4, e r| + ∑ r : Fin 4, |(c.getD r 0 : ℝ) * Y r j - e r| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |∑ r : Fin 4, e r| + ∑ r : Fin 4, |(c.getD r 0 : ℝ)| :=
        add_le_add_right (Finset.sum_le_sum fun r _ => he r) _

/-- **Lemma D2-rules (4)**: at a box of width `1` the final test does not discard `Y`. -/
theorem finalB_sound {P : MProb} {tests : List (List ℤ)} (H : Hyp P tests Y) {l : Array Int} (h : Inv Y l)
    (hw : ∀ r j : Fin 4, NN - g l (16 * r + 2 ^ (j : ℕ)) - g l ((16 * r + 2 ^ (j : ℕ)) ^^^ 15) ≤ 1) :
    finalB P l = false := by
  rw [Bool.eq_false_iff]
  intro hf
  simp only [finalB, List.any_eq_true, H.rules, List.mem_map, decide_eq_true_eq] at hf
  obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := hf
  have hcc : (mkRule P.idx P.signs P.support c).c = c := rfl
  rw [hcc] at hlt
  set F : ℕ → ℤ := fun bit => iabs (((List.range 4).map fun r =>
    (if (P.signs.getD r 0) &&& bit = 0 then c.getD r 0 else -c.getD r 0) * g l (16 * r + bit)).foldl (· + ·) 0) +
      P.maxNorm with hF
  have hu : (([1, 2, 4, 8] : List ℕ).map F).foldl (· + ·) 0 = F 1 + F 2 + F 4 + F 8 := by simp
  rw [hu] at hlt
  have col : ∀ j : Fin 4, |∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j| ≤ (F (2 ^ (j : ℕ)) : ℝ) := by
    intro j
    have := col_bound H.rowN H.sign H.signs16 h hw c j
    simp only [hF]; push_cast [iabs_cast]
    linarith [H.norm c hc]
  have c0 := col 0; have c1 := col 1; have c2 := col 2; have c3 := col 3
  have hp := H.pass c hc
  unfold Passes at hp
  rw [Fin.sum_univ_four] at hp
  have : ((P.idx * NN : ℤ) : ℝ) ≤ (F 1 + F 2 + F 4 + F 8 : ℤ) := by
    push_cast
    have e0 : F (2 ^ ((0 : Fin 4) : ℕ)) = F 1 := rfl
    have e1 : F (2 ^ ((1 : Fin 4) : ℕ)) = F 2 := rfl
    have e2 : F (2 ^ ((2 : Fin 4) : ℕ)) = F 4 := rfl
    have e3 : F (2 ^ ((3 : Fin 4) : ℕ)) = F 8 := rfl
    rw [e0] at c0; rw [e1] at c1; rw [e2] at c2; rw [e3] at c3
    linarith
  exact absurd hlt (not_lt.mpr (by exact_mod_cast this))

/-! ## Lemma D2-tree -/

/-- The 16 singleton indices. -/
def singles : List ℕ := [0, 16, 32, 48].flatMap fun b => [b + 1, b + 2, b + 4, b + 8]

theorem singles_spec : ∀ i ∈ singles, i < 64 := by decide
theorem singles_mem : ∀ r < 4, ∀ j < 4, 16 * r + 2 ^ j ∈ singles := by decide

/-- The width of the interval at index `i`. -/
def wid (l : Array Int) (i : ℕ) : Int := NN - g l i - g l (i ^^^ 15)

lemma fold_widest (l : Array Int) : ∀ (L : List ℕ) (acc : Int × ℕ),
    let res := L.foldl (fun (acc : Int × ℕ) i => if acc.1 < wid l i then (wid l i, i) else acc) acc
    (∀ i ∈ L, wid l i ≤ res.1) ∧ acc.1 ≤ res.1 ∧ (res = acc ∨ (res.2 ∈ L ∧ res.1 = wid l res.2))
  | [], acc => by simp
  | i :: L, acc => by
    dsimp only
    rw [List.foldl_cons]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := fold_widest l L (wid l i, i)
      refine ⟨?_, h.le.trans h2, ?_⟩
      · intro k hk; rcases List.mem_cons.mp hk with rfl | hk
        · exact h2
        · exact h1 k hk
      · rcases h3 with e | ⟨m, e⟩
        · right; rw [e]; exact ⟨List.mem_cons_self .., rfl⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, e⟩
    · obtain ⟨h1, h2, h3⟩ := fold_widest l L acc
      refine ⟨?_, h2, ?_⟩
      · intro k hk; rcases List.mem_cons.mp hk with rfl | hk
        · exact (not_lt.mp h).trans h2
        · exact h1 k hk
      · rcases h3 with e | ⟨m, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, e⟩

lemma widest_spec (l : Array Int) :
    (∀ i ∈ singles, wid l i ≤ (widestOf l).1) ∧ (0 < (widestOf l).1 → (widestOf l).2 ∈ singles ∧
      (widestOf l).1 = wid l (widestOf l).2) := by
  have hdef : widestOf l = List.foldl (fun (acc : Int × ℕ) i => if acc.1 < wid l i then (wid l i, i) else acc)
      (0, 0) singles := rfl
  obtain ⟨h1, -, h3⟩ := fold_widest l singles (0, 0)
  rw [hdef]
  refine ⟨h1, fun hp => ?_⟩
  rcases h3 with e | h
  · exact absurd hp (by rw [e]; simp)
  · exact h

variable (Y) in
/-- The conclusion of the search, scaled: `θ p N⁴ < 1600 |det Y|`. -/
def Big (P : MProb) : Prop := (P.threshold * P.idx * NN ^ 4 : ℝ) < 1600 * |Y.det|

lemma above_sound {P : MProb} {tests : List (List ℤ)} (H : Hyp P tests Y) {l : Array Int} (h : Inv Y l)
    (ha : above P l = true) : Big Y P := by
  unfold above at ha
  rw [decide_eq_true_eq] at ha
  obtain ⟨d1, d2⟩ := detIv_sound H.rowN H.sign H.signs16 h
  have ha' : ((P.threshold * P.idx * NN ^ 4 : ℤ) : ℝ) < ((max (detIv P.signs l).1 (-(detIv P.signs l).2) * 1600 : ℤ) : ℝ) := by
    exact_mod_cast ha
  push_cast at ha'
  unfold Big
  rcases le_total (detIv P.signs l).1 (-(detIv P.signs l).2) with hm | hm
  · rw [max_eq_right (by exact_mod_cast hm)] at ha'
    have : -Y.det ≤ |Y.det| := neg_le_abs _
    linarith
  · rw [max_eq_left (by exact_mod_cast hm)] at ha'
    have : Y.det ≤ |Y.det| := le_abs_self _
    linarith

/-- **Lemma D2-tree**: if the search closes at a box containing `Y`, then `θ p N⁴ < 1600 |det Y|`. -/
theorem visit_sound {P : MProb} {tests : List (List ℤ)} (H : Hyp P tests Y) :
    ∀ (f : ℕ) (l : Array Int) (n : ℕ), (visit P f l n).1 = true → Inv Y l → Big Y P
  | 0, l, n, hv, _ => by simp [visit] at hv
  | f + 1, l, n, hv, h => by
    obtain ⟨l', e, h'⟩ := propagate_sound H 5 l h
    simp only [visit, e] at hv
    split_ifs at hv with ha hw
    · exact above_sound H h' ha
    · -- width one everywhere
      exfalso
      obtain ⟨hall, -⟩ := widest_spec l'
      have hw' : ∀ r j : Fin 4, NN - g l' (16 * r + 2 ^ (j : ℕ)) - g l' ((16 * r + 2 ^ (j : ℕ)) ^^^ 15) ≤ 1 :=
        fun r j => (hall _ (singles_mem r r.2 j j.2)).trans hw
      rw [finalB_sound H h' hw'] at hv
      exact Bool.false_ne_true hv
    · obtain ⟨-, hsp⟩ := widest_spec l'
      have hpos : 0 < (widestOf l').1 := by omega
      obtain ⟨hmem, hwe⟩ := hsp hpos
      set i := (widestOf l').2
      set wd := (widestOf l').1
      have hi := singles_spec i hmem
      have hx := xor15 i hi
      have g0 := (h' i hi).1
      have g1 := (h' (i ^^^ 15) hx.2.2.1).1
      have hwd : wd = NN - g l' i - g l' (i ^^^ 15) := hwe
      set mid := g l' i + wd / 2
      have hm0 : 0 ≤ mid := by have : 0 ≤ wd / 2 := Int.ediv_nonneg hpos.le (by norm_num); omega
      have hm1 : 0 ≤ NN - mid := by
        have : wd / 2 ≤ wd := Int.ediv_le_self _ hpos.le
        omega
      rcases hv1 : visit P f (l'.setIfInBounds i mid) (n + 1) with ⟨b1, n1⟩
      rw [hv1] at hv
      cases b1
      · simp at hv
      simp only at hv
      by_cases hy : (mid : ℝ) ≤ Mi Y i
      · exact visit_sound H f _ _ (by rw [hv1]) (inv_set h' hm0 hy)
      · refine visit_sound H f _ _ hv (inv_set h' hm1 ?_)
        rw [Mi_xor H.rowN hi]; push_cast; linarith [not_le.mp hy]

/-! ## Frame coordinates -/

lemma M_smul (t : ℝ) (ht : 0 ≤ t) (X : Matrix (Fin 4) (Fin 4) ℝ) (r : Fin 4) (A : ℕ) :
    M (t • X) r A = t * M X r A := by
  simp only [M, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- **Lemma D2-tree** in frame coordinates: rows of norm `2`, the sign pattern and supports of `P`, the tests
`‖cX‖ ≥ 2p`, and the initial box `l` (`2²² L_r(A) ≤ 2²² μ_r(A)`). A closed search gives `θ p < 100 |det X|`. -/
theorem search_sound {P : MProb} {tests : List (List ℤ)} {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : ∀ r, ∑ j, |X r j| = 2) (hs : SignOK P.signs X) (hp : SuppOK P.support X)
    (hsp16 : ∀ r < 4, P.support.getD r 0 < 16) (hsg16 : ∀ r < 4, P.signs.getD r 0 < 16)
    (hnorm : ∀ c ∈ tests, ∑ r : Fin 4, |(c.getD r 0 : ℝ)| ≤ P.maxNorm)
    (hrules : P.rules = tests.map (mkRule P.idx P.signs P.support)) (hlen : ∀ c ∈ tests, c.length = 4)
    (hpass : ∀ c ∈ tests, 2 * (P.idx : ℝ) ≤ ∑ j : Fin 4, |∑ r : Fin 4, (c.getD r 0 : ℝ) * X r j|)
    {l : Array Int} (hl : ∀ i < 64, 0 ≤ g l i ∧ (g l i : ℝ) ≤ 4194304 * Mi X i)
    {f n : ℕ} (hv : (visit P f l n).1 = true) : (P.threshold * P.idx : ℝ) < 100 * |X.det| := by
  set t : ℝ := 4194304
  have ht : (0 : ℝ) ≤ t := by norm_num
  have hNt : (NN : ℝ) = 2 * t := by simp [NN, t]; norm_num
  have H : Hyp P tests (t • X) := by
    refine ⟨fun r => ?_, fun r j => ?_, fun r j hb => ?_, hsp16, hsg16, hnorm, hrules, hlen, fun c hc => ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, ← Finset.mul_sum, hX r, hNt]; ring
    · have := hs r j; simp only [Matrix.smul_apply, smul_eq_mul]
      split_ifs at this ⊢ <;> nlinarith
    · simp [hp r j hb]
    · unfold Passes
      have : ∀ j : Fin 4, |∑ r : Fin 4, (c.getD r 0 : ℝ) * (t • X) r j| = t * |∑ r : Fin 4, (c.getD r 0 : ℝ) * X r j| := by
        intro j
        have e : ∑ r : Fin 4, (c.getD r 0 : ℝ) * (t • X) r j = t * ∑ r : Fin 4, (c.getD r 0 : ℝ) * X r j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
        rw [e, abs_mul, abs_of_nonneg ht]
      simp only [this, ← Finset.mul_sum, hNt]
      nlinarith [hpass c hc]
  have hinv : Inv (t • X) l := by
    intro i hi
    refine ⟨(hl i hi).1, ?_⟩
    simp only [Mi, M_smul t ht]
    exact (hl i hi).2
  have hb := visit_sound H f l n hv hinv
  unfold Big at hb
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_nonneg ht, hNt] at hb
  have : (0 : ℝ) < t ^ 4 := by positivity
  nlinarith

end MassBox

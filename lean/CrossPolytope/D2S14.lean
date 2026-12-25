import CrossPolytope.D2S910
import CrossPolytope.D2S14Words
import CrossPolytope.D2Problems14
import CrossPolytope.MassAffineSound

/-!
# Stratum 14 is excluded (paper v1n §5.6, Lemmas D2-14hand, D2-comp14, Proposition D2-masses for `s = 14`)

`Γ₁₄ = ℤ⁴ + ℤ(1, 1, 2, 2)/5`, `p = 5`. The vectors `u = (X₁ + X₂ + 2X₃ + 2X₄)/5` and `w = (2X₁ + 2X₂ − X₃ − X₄)/5`
lie in `Λ`, so the cut tests `σ·(5u) ≥ 10`, `τ·(5w) ≥ 10` hold for their sign vectors. The three steps of the paper:
`|H| = 2` for every valid `(σ, τ)` (else Lemma D2-14hand (2) and the search 𝓔₁), so `u`, `w` have no zero
coordinate, then the positive diagonal and an orbit word to a representative of 𝓔₂ (the search 𝓔₂).
The searches are the run fact `fact14` (`visitA` with the affine rule, `MassAffineSound`).
-/

open Matrix MassBox MassData

namespace CrossPolytope

/-! ## Data -/

/-- The third map `(X₁, X₂, X₃, X₄) ↦ (X₃, X₄, −X₁, −X₂)` as a row move. -/
def piB : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
def gB : Fin 4 → ℤ := ![1, 1, -1, -1]

/-- The generators of the group of 𝓔₂: row swaps `12`, `34`, column swaps `12`, `34`, and the third map followed by
negating the columns `1, 2` and interchanging the column pairs. -/
def gens14 : List Gen :=
  [⟨1, fun _ => false, Equiv.swap 0 1, fun _ => false⟩, ⟨1, fun _ => false, Equiv.swap 2 3, fun _ => false⟩,
   ⟨Equiv.swap 0 1, fun _ => false, 1, fun _ => false⟩, ⟨Equiv.swap 2 3, fun _ => false, 1, fun _ => false⟩,
   ⟨piB, fun k => decide (k = 2 ∨ k = 3), piB, fun r => decide (r = 2 ∨ r = 3)⟩]

/-- Insert a zero bit at position `r` into a 3-bit code. -/
def ins (r t : ℕ) : ℕ := (t &&& (2 ^ r - 1)) ||| ((t >>> r) <<< (r + 1))

/-- The pattern of four sign masks, full supports. -/
def pat14 (c : List ℕ) : Pat := ⟨fun r k => (c.getD r 0).testBit k, fun _ _ => true⟩

/-- Every pattern with nonnegative diagonal reaches a representative of 𝓔₂. -/
def wordsOK14 : Bool :=
  (List.range 8).all fun t0 => (List.range 8).all fun t1 => (List.range 8).all fun t2 => (List.range 8).all fun t3 =>
    let e := (words14.getD t0 []).getD (64 * t1 + 8 * t2 + t3) (0, [])
    decide (e.1 < cases14b.length) &&
      matchB (applyP gens14 e.2 (pat14 [ins 0 t0, ins 1 t1, ins 2 t2, ins 3 t3])) (pat14 (cases14b.getD e.1 []))

theorem words_ok14 : wordsOK14 = true := by decide +kernel

/-- The list `𝓔₁` as a comprehension. -/
def single14 : List (List ℕ) :=
  (List.range 8).flatMap fun a => ([2, 10] : List ℕ).flatMap fun b => (List.range 16).flatMap fun c =>
    ((List.range 16).filter fun d => decide (c ≤ d)).map fun d => [2 * a, b, c, d]

theorem cases14a_eq : cases14a = single14 := by decide +kernel

/-- Membership of the tests and of `(1, 1, 2, 2)`, `(2, 2, −1, −1)` in `5Γ₁₄`; the moves keep the tests. -/
theorem s14_data : stP 14 = 5 ∧ (tests14.all fun c => memOK 14 (toV c) && decide (toV c ≠ 0)) = true ∧
    memOK 14 ![1, 1, 2, 2] = true ∧ memOK 14 ![2, 2, -1, -1] = true ∧
    closedRow tests14 (Equiv.swap 0 1) one4 = true ∧ closedRow tests14 (Equiv.swap 2 3) one4 = true ∧
    closedRow tests14 piB gB = true ∧ closedGens tests14 gens14 = true ∧
    (tests14.all fun c => decide (c.length = 4) &&
      decide (|c.getD 0 0| + |c.getD 1 0| + |c.getD 2 0| + |c.getD 3 0| ≤ 12)) = true ∧
    [2, -3, -1, -1] ∈ tests14 := by
  decide +kernel

/-! ## Cut values -/

/-- The signed test value `Σ_k s_k (cY)_k`. -/
noncomputable def cv (c s : Fin 4 → ℤ) (Y : Mat) : ℝ := ∑ k : Fin 4, (s k : ℝ) * ∑ r : Fin 4, (c r : ℝ) * Y r k

def cu : Fin 4 → ℤ := ![1, 1, 2, 2]
def cw : Fin 4 → ℤ := ![2, 2, -1, -1]

/-- A sign vector (`true` is `−1`). -/
def sgv (b : Fin 4 → Bool) : Fin 4 → ℤ := fun k => sg (b k)

/-- `σ·(5u) ≥ 10` and `τ·(5w) ≥ 10`. -/
def Valid (Y : Mat) (σ τ : Fin 4 → Bool) : Prop := 10 ≤ cv cu (sgv σ) Y ∧ 10 ≤ cv cw (sgv τ) Y

/-- The frame conditions of stratum 14. -/
def Good14 (Y : Mat) : Prop := GoodT tests14 5 Y

lemma sg_xor (a b : Bool) : ((sg (xor a b) : ℤ) : ℝ) = (sg a : ℝ) * (sg b : ℝ) := by
  cases a <;> cases b <;> simp [sg]

lemma cv_col (c : Fin 4 → ℤ) (s : Fin 4 → Bool) (p : Equiv.Perm (Fin 4)) (eb : Fin 4 → Bool) (Y : Mat) :
    cv c (sgv s) (colMove p (fun k => (sg (eb k) : ℝ)) Y) =
      cv c (sgv fun j => xor (s (p.symm j)) (eb (p.symm j))) Y := by
  unfold cv colMove sgv
  rw [← Equiv.sum_comp p.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.apply_symm_apply, sg_xor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma cv_row (c s : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (g : Fin 4 → ℤ) (Y : Mat) :
    cv c s (rowMove π g Y) = cv (rowTest π g c) s Y := by
  unfold cv rowMove rowTest; congr 1; ext k; congr 1
  symm
  rw [← Equiv.sum_comp π (fun r => ((g (π.symm r) * c (π.symm r) : ℤ) : ℝ) * Y r k)]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast; ring

lemma cv_neg (c s : Fin 4 → ℤ) (Y : Mat) : cv (-c) s Y = cv c (-s) Y := by
  unfold cv; congr 1; ext k; simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

lemma sgv_not (b : Fin 4 → Bool) : sgv (fun k => !b k) = -sgv b := by
  ext k; cases h : b k <;> simp [sgv, sg, h]

theorem rowTest_facts : rowTest (Equiv.swap 0 1) one4 cu = cu ∧ rowTest (Equiv.swap 0 1) one4 cw = cw ∧
    rowTest (Equiv.swap 2 3) one4 cu = cu ∧ rowTest (Equiv.swap 2 3) one4 cw = cw ∧
    rowTest piB gB cu = -cw ∧ rowTest piB gB cw = cu := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext r; fin_cases r <;> decide)

/-! ## The search in frame coordinates -/

/-- `CutPasses` in frame units. -/
noncomputable def cutF (c : List ℤ) (m : ℕ) (X : Mat) : ℝ := ∑ j : Fin 4, sgn m j * ∑ r : Fin 4, (c.getD r 0 : ℝ) * X r j

lemma dd_budget (k : ℤ) : DD ∣ NN * k / 2 := by
  rw [NN_half]; exact ⟨256 * k, by unfold DD; ring⟩

theorem prob14_rules (split : ℕ) (signs : List ℕ) :
    (prob14 split 81 signs).1.rules = [mkCut 5 signs [1, 1, 2, 2] 0, mkCut 5 signs [2, 2, -1, -1]
      (if split = 1 then 14 else 12)] ++ tests14.map (mkRule 5 signs [15, 15, 15, 15]) := rfl

lemma passes_of_cut {idx : ℤ} {c : List ℤ} {m : ℕ} {Y : Mat} (h : CutPasses idx c m Y) : Passes idx c Y := by
  unfold CutPasses at h; unfold Passes
  refine h.trans (Finset.sum_le_sum fun j _ => ?_)
  unfold sgn; split_ifs
  · rw [neg_one_mul]; exact neg_le_abs _
  · rw [one_mul]; exact le_abs_self _

/-- **Lemmas D2-tree and D2-affine for stratum 14** in frame coordinates: a closed search of `prob14` gives
`5 · 81/100 < |det X|`. -/
theorem search14_sound {split : ℕ} {signs : List ℕ} {X : Mat} (hX : ∀ r, ∑ j, |X r j| = 2)
    (hs : SignOK signs X) (h16 : ∀ r < 4, signs.getD r 0 < 16) (hT : ∀ c ∈ tests14, 10 ≤ tv (toV c) X)
    (hc1 : 10 ≤ cutF [1, 1, 2, 2] 0 X) (hc2 : 10 ≤ cutF [2, 2, -1, -1] (if split = 1 then 14 else 12) X)
    (hl : ∀ i < 64, 0 ≤ g (prob14 split 81 signs).2 i ∧ (g (prob14 split 81 signs).2 i : ℝ) ≤ 4194304 * Mi X i)
    (hv : (runOne14 (prob14 split 81 signs)).1 = true) : (81 * 5 : ℝ) < 100 * |X.det| := by
  set P := (prob14 split 81 signs).1
  set t : ℝ := 4194304
  have ht : (0 : ℝ) ≤ t := by norm_num
  have hNt : (NN : ℝ) = 2 * t := by simp [NN, t]; norm_num
  obtain ⟨-, -, -, -, -, -, -, -, hTN, -⟩ := s14_data
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hTN
  have hsc : ∀ c : List ℤ, ∀ j : Fin 4, ∑ r : Fin 4, (c.getD r 0 : ℝ) * (t • X) r j =
      t * ∑ r : Fin 4, (c.getD r 0 : ℝ) * X r j := fun c j => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hN : RowN (t • X) := fun r => by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, ← Finset.mul_sum, hX r, hNt]; ring
  have hS : SignOK signs (t • X) := fun r j => by
    have := hs r j; simp only [Matrix.smul_apply, smul_eq_mul]
    split_ifs at this ⊢ <;> nlinarith
  have hcut : ∀ (c : List ℤ) (m : ℕ), 10 ≤ cutF c m X → CutPasses 5 c m (t • X) := by
    intro c m h
    unfold CutPasses; unfold cutF at h
    have e : ∑ j : Fin 4, sgn m j * ∑ r : Fin 4, (c.getD r 0 : ℝ) * (t • X) r j =
        t * ∑ j : Fin 4, sgn m j * ∑ r : Fin 4, (c.getD r 0 : ℝ) * X r j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hsc]; ring
    rw [e, hNt]; push_cast; nlinarith
  have hpass : ∀ c ∈ tests14, Passes 5 c (t • X) := by
    intro c hc
    unfold Passes
    have := hT c hc
    unfold tv toV at this
    simp only [hsc, abs_mul, abs_of_nonneg ht, ← Finset.mul_sum, hNt]
    push_cast; nlinarith
  have hsupp : SuppOK [15, 15, 15, 15] (t • X) := fun r j hb => by
    exfalso; fin_cases r <;> fin_cases j <;> simp at hb <;> exact absurd hb (by decide)
  have hsp : ∀ r < 4, ([15, 15, 15, 15] : List ℕ).getD r 0 < 16 := by decide
  have hmem : ∀ R ∈ P.rules, R = mkCut 5 signs [1, 1, 2, 2] 0 ∨
      R = mkCut 5 signs [2, 2, -1, -1] (if split = 1 then 14 else 12) ∨
      ∃ c ∈ tests14, R = mkRule 5 signs [15, 15, 15, 15] c := by
    intro R hR
    rw [prob14_rules] at hR
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hR
    rcases hR with h | h | ⟨c, hc, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, hc, h.symm⟩)
  have H : HypA P (t • X) := by
    refine ⟨hN, hS, h16, fun R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩
    · rcases hmem R hR with rfl | rfl | ⟨c, hc, rfl⟩
      · exact mkCut_ok hN hS rfl (hcut _ _ hc1)
      · exact mkCut_ok hN hS rfl (hcut _ _ hc2)
      · exact mkRule_ok hN hS hsupp hsp (hTN c hc).1 (hpass c hc)
    · rcases hmem R hR with rfl | rfl | ⟨c, hc, rfl⟩
      · exact passes_of_cut (hcut _ _ hc1)
      · exact passes_of_cut (hcut _ _ hc2)
      · exact hpass c hc
    · have e : ∀ x : ℤ, |(x : ℝ)| = ((|x| : ℤ) : ℝ) := fun x => (Int.cast_abs).symm
      have h12 : (P.maxNorm : ℝ) = 12 := by simp [P, prob14]
      rw [h12]
      rcases hmem R hR with rfl | rfl | ⟨c, hc, rfl⟩
      · simp [mkCut, Fin.sum_univ_four]; norm_num
      · simp [mkCut, Fin.sum_univ_four]; norm_num
      · have := (hTN c hc).2
        simp only [mkRule, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 4) : ℕ) = 3 from rfl, e]
        exact_mod_cast this
  have hb : ∀ R ∈ P.rules, DD ∣ R.budget := by
    intro R hR
    rcases hmem R hR with rfl | rfl | ⟨c, hc, rfl⟩ <;> exact dd_budget _
  have hθ : 0 ≤ P.idx * P.threshold := by simp [P, prob14]
  have hinv : Inv (t • X) (prob14 split 81 signs).2 := by
    intro i hi
    refine ⟨(hl i hi).1, ?_⟩
    simp only [Mi, M_smul t ht]
    exact (hl i hi).2
  have hbig := visitA_sound H _ (fun l act hl ha hh => affine14_sound H hb hθ hl ha hh) 1000 _ 0 hv hinv
  unfold Big at hbig
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_nonneg ht, hNt] at hbig
  have e1 : (P.threshold : ℝ) = 81 := by simp [P, prob14]
  have e2 : (P.idx : ℝ) = 5 := by simp [P, prob14]
  rw [e1, e2] at hbig
  have : (0 : ℝ) < t ^ 4 := by positivity
  nlinarith

end CrossPolytope

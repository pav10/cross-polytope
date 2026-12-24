import CrossPolytope.D2Glue
import CrossPolytope.D2S910Words

/-!
# Strata 9 and 10 are excluded (paper v1n §5.6, Lemma D2-910 and Proposition D2-masses for `s = 9, 10`)

A sign/support pattern `(ε, σ)` constrains a frame: `Y r k = 0` off `σ`, `Y r k ≤ 0` where `ε`, `≥ 0` elsewhere
(`PatOK`).  The moves of Lemma D2-910 (signed permutations of rows and columns that keep the tests) act on
patterns (`actP`); the words of `D2S910Words.lean` take every start pattern `(b, a, a')` to a case of
`cases9`/`cases10`, kernel-checked (`words_ok`).
-/

open Matrix MassBox MassData

namespace CrossPolytope

/-- Sign and support pattern. -/
structure Pat where
  eps : Fin 4 → Fin 4 → Bool
  sp : Fin 4 → Fin 4 → Bool

def PatOK (P : Pat) (Y : Mat) : Prop :=
  ∀ r k, (P.sp r k = false → Y r k = 0) ∧ (P.eps r k = true → Y r k ≤ 0) ∧ (P.eps r k = false → 0 ≤ Y r k)

/-- The pattern of a triple `(b, a, a')`: signs `[a, a', 0, 0]`, supports `supp910 b`. -/
def patOf (c : List ℕ) : Pat :=
  ⟨fun r k => ([c.getD 1 0, c.getD 2 0, 0, 0].getD r 0).testBit k, fun r k => ((supp910 (c.getD 0 1)).getD r 0).testBit k⟩

/-- A move: `Y' r k = sg(en k) · sg(gn r) · Y (π r) (τ k)`. -/
structure Gen where
  tau : Equiv.Perm (Fin 4)
  en : Fin 4 → Bool
  pi : Equiv.Perm (Fin 4)
  gn : Fin 4 → Bool

def sg (b : Bool) : ℤ := if b then -1 else 1

noncomputable def mv (g : Gen) (Y : Mat) : Mat :=
  colMove g.tau (fun k => (sg (g.en k) : ℝ)) (rowMove g.pi (fun r => sg (g.gn r)) Y)

def actP (g : Gen) (P : Pat) : Pat :=
  ⟨fun r k => xor (xor (P.eps (g.pi r) (g.tau k)) (g.en k)) (g.gn r), fun r k => P.sp (g.pi r) (g.tau k)⟩

lemma abs_sg (b : Bool) : |((sg b : ℤ) : ℝ)| = 1 := by cases b <;> simp [sg]

lemma sg_key : ∀ (a b c : Bool) (x : ℝ), (c = true → x ≤ 0) → (c = false → 0 ≤ x) →
    (xor (xor c a) b = true → ((sg a : ℤ) : ℝ) * (((sg b : ℤ) : ℝ) * x) ≤ 0) ∧
      (xor (xor c a) b = false → 0 ≤ ((sg a : ℤ) : ℝ) * (((sg b : ℤ) : ℝ) * x)) := by
  intro a b c x h1 h2
  cases a <;> cases b <;> cases c <;> simp only [sg, Bool.xor_true, Bool.xor_false, Bool.not_true,
    Bool.not_false, if_true, if_false, Bool.false_eq_true, Int.cast_neg, Int.cast_one, true_implies,
    false_implies, reduceCtorEq, IsEmpty.forall_iff, and_true, true_and, forall_const] at h1 h2 ⊢ <;>
    first | linarith | (constructor <;> linarith) | skip

lemma pat_mv {P : Pat} {Y : Mat} (h : PatOK P Y) (g : Gen) : PatOK (actP g P) (mv g Y) := by
  intro r k
  obtain ⟨h0, h1, h2⟩ := h (g.pi r) (g.tau k)
  have := sg_key (g.en k) (g.gn r) _ _ h1 h2
  simp only [actP, mv, colMove, rowMove]
  exact ⟨fun hs => by rw [h0 hs]; ring, this.1, this.2⟩

def g0 : Gen := ⟨1, fun _ => false, 1, fun _ => false⟩

def applyP (gs : List Gen) (w : List ℕ) (P : Pat) : Pat := w.foldl (fun Q i => actP (gs.getD i g0) Q) P

/-- Pattern match: same supports, same signs on the supports. -/
def matchB (P Q : Pat) : Bool :=
  (List.finRange 4).all fun r => (List.finRange 4).all fun k =>
    (P.sp r k == Q.sp r k) && (!P.sp r k || P.eps r k == Q.eps r k)

def gens9 : List Gen :=
  [⟨Equiv.swap 0 1, fun _ => false, 1, fun _ => false⟩, ⟨Equiv.swap 1 2, fun _ => false, 1, fun _ => false⟩,
   ⟨Equiv.swap 2 3, fun _ => false, 1, fun _ => false⟩,
   ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun _ => false, Equiv.swap 2 3, fun _ => false⟩,
   ⟨1, fun _ => false, Equiv.swap 0 1, fun _ => false⟩, ⟨1, fun _ => false, 1, fun r => decide (r = 0)⟩,
   ⟨1, fun _ => false, 1, fun r => decide (r = 1)⟩,
   ⟨1, fun k => decide (k = 0), 1, fun r => decide (r = 2)⟩,
   ⟨1, fun k => decide (k = 0 ∨ k = 1), 1, fun r => decide (r = 2)⟩]

def gens10 : List Gen := gens9.take 7

/-- Every start triple reaches a case. -/
def wordsOK (gs : List Gen) (cs : List (List ℕ)) (ws : List (ℕ × List ℕ)) : Bool :=
  (List.range 512).all fun i =>
    let e := ws.getD i (0, [])
    decide (e.1 < cs.length) && matchB (applyP gs e.2 (patOf [i / 256 + 1, i / 16 % 16, i % 16])) (patOf (cs.getD e.1 []))

theorem words_ok9 : wordsOK gens9 cases9 words9 = true := by decide +kernel

theorem words_ok10 : wordsOK gens10 cases10 words10 = true := by decide +kernel

/-! ## Soundness of patterns and words -/

noncomputable def applyM (gs : List Gen) (w : List ℕ) (Y : Mat) : Mat := w.foldl (fun Z i => mv (gs.getD i g0) Z) Y

lemma getD_mem (gs : List Gen) (i : ℕ) : gs.getD i g0 ∈ g0 :: gs := by
  induction gs generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp
    | succ n => have := ih n; simp only [List.getD_cons_succ]; simp only [List.mem_cons] at this ⊢; tauto

def closedGens (T : List (List ℤ)) (gs : List Gen) : Bool :=
  (g0 :: gs).all fun g => closedRow T g.pi (fun r => sg (g.gn r))

lemma mv_good {T : List (List ℤ)} {p : ℝ} {Y : Mat} (h : GoodT T p Y) {g : Gen}
    (hc : closedRow T g.pi (fun r => sg (g.gn r)) = true) : GoodT T p (mv g Y) :=
  colMove_good (rowMove_good h (fun r => abs_sg _) hc) g.tau (fun k => abs_sg _)

lemma mv_det (g : Gen) (Y : Mat) : |(mv g Y).det| = |Y.det| := by
  rw [mv, colMove_det _ (fun k => abs_sg _), rowMove_det _ (fun r => abs_sg _)]

lemma word_sound {T : List (List ℤ)} {p : ℝ} {gs : List Gen} (hc : closedGens T gs = true) (w : List ℕ) :
    ∀ {P : Pat} {Y : Mat}, PatOK P Y → GoodT T p Y →
      PatOK (applyP gs w P) (applyM gs w Y) ∧ GoodT T p (applyM gs w Y) ∧ |(applyM gs w Y).det| = |Y.det| := by
  simp only [closedGens, List.all_eq_true] at hc
  unfold applyP applyM
  induction w with
  | nil => intro P Y hP hG; exact ⟨hP, hG, rfl⟩
  | cons i w ih =>
    intro P Y hP hG
    obtain ⟨a, b, c⟩ := ih (pat_mv hP (gs.getD i g0)) (mv_good hG (hc _ (getD_mem gs i)))
    exact ⟨a, b, c.trans (mv_det _ _)⟩

lemma matchB_sound {P Q : Pat} (hm : matchB P Q = true) {Y : Mat} (h : PatOK P Y) : PatOK Q Y := by
  simp only [matchB, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hm
  intro r k
  obtain ⟨hs, he⟩ := hm r k
  obtain ⟨h0, h1, h2⟩ := h r k
  cases hp : P.sp r k
  · have := h0 hp; rw [← hs, hp]; exact ⟨fun _ => this, fun _ => this.le, fun _ => this.ge⟩
  · rcases he with he | he
    · rw [hp] at he; exact absurd he (by decide)
    · rw [← hs, hp, ← he]; exact ⟨fun h => absurd h (by decide), h1, h2⟩

lemma patOf_sound {c : List ℕ} {Y : Mat} (h : PatOK (patOf c) Y) :
    SignOK [c.getD 1 0, c.getD 2 0, 0, 0] Y ∧ SuppOK (supp910 (c.getD 0 1)) Y := by
  refine ⟨fun r j => ?_, fun r j hj => (h r j).1 hj⟩
  obtain ⟨-, h1, h2⟩ := h r j
  simp only [patOf] at h1 h2
  split_ifs with hb
  · exact h1 hb
  · exact h2 (by simpa using hb)

/-! ## Lemma D2-910: the normal form -/

theorem supp910_bits : ∀ b ∈ ([1, 2] : List ℕ), ∀ k : Fin 4, (2 ^ b - 1).testBit k = decide (k.val < b) ∧
    (15 - (2 ^ b - 1)).testBit k = !decide (k.val < b) := by decide

theorem sort_supp : ∀ u : Fin 4 → Bool, 1 ≤ cnt u → cnt u ≤ 2 → ∃ σ : Equiv.Perm (Fin 4),
    ∀ j : Fin 4, u (σ j) = decide (j.val < cnt u) := by decide

def one4 : Fin 4 → ℤ := fun _ => 1

theorem t15 : ∀ k : Fin 4, Nat.testBit 15 k = true := by decide

/-- Rows `3, 4` nonnegative with disjoint supports, row 3 supported on the first `b ≤ 2` columns. -/
theorem reduce910 {T : List (List ℤ)} {Y : Mat} (hG : GoodT T 4 Y) (hsw : closedRow T (Equiv.swap 2 3) one4 = true)
    (hd : ∀ k, Y 2 k * Y 3 k = 0) : ∃ Y' : Mat, ∃ b ∈ ([1, 2] : List ℕ), ∃ a < 16, ∃ a' < 16,
      GoodT T 4 Y' ∧ |Y'.det| = |Y.det| ∧ PatOK (patOf [b, a, a']) Y' := by
  -- column signs
  set e : Fin 4 → ℝ := fun k => if Y 2 k + Y 3 k < 0 then -1 else 1
  have he : ∀ k, |e k| = 1 := fun k => by simp only [e]; split_ifs <;> simp
  set Y1 := colMove 1 e Y
  have h1 : GoodT T 4 Y1 := colMove_good hG 1 he
  have d1 : |Y1.det| = |Y.det| := colMove_det 1 he Y
  have n1 : ∀ k, 0 ≤ Y1 2 k ∧ 0 ≤ Y1 3 k ∧ Y1 2 k * Y1 3 k = 0 := by
    intro k
    simp only [Y1, colMove, Equiv.Perm.coe_one, id, e]
    have := hd k
    rcases mul_eq_zero.1 this with h0 | h0 <;> rw [h0] <;> split_ifs with hn <;> refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith
  -- row swap if row 3 has three or more nonzero entries
  have hg : ∀ r, |((one4 r : ℤ) : ℝ)| = 1 := fun r => by simp [one4]
  have step : ∃ Y2 : Mat, GoodT T 4 Y2 ∧ |Y2.det| = |Y.det| ∧
      (∀ k, 0 ≤ Y2 2 k ∧ 0 ≤ Y2 3 k ∧ Y2 2 k * Y2 3 k = 0) ∧ cnt (fun k => decide (Y2 2 k ≠ 0)) ≤ 2 := by
    by_cases hc : 3 ≤ cnt (fun k => decide (Y1 2 k ≠ 0))
    · have e23 : ∀ k, rowMove (Equiv.swap 2 3) one4 Y1 2 k = Y1 3 k ∧
          rowMove (Equiv.swap 2 3) one4 Y1 3 k = Y1 2 k := fun k => by
        simp [rowMove, one4, Equiv.swap_apply_left, Equiv.swap_apply_right]
      refine ⟨rowMove (Equiv.swap 2 3) one4 Y1, rowMove_good h1 hg hsw, by rw [rowMove_det _ hg, d1],
        fun k => ?_, cnt_flip _ _ (fun k hk => ?_) hc⟩
      · rw [(e23 k).1, (e23 k).2]; exact ⟨(n1 k).2.1, (n1 k).1, by rw [mul_comm]; exact (n1 k).2.2⟩
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not, (e23 k).1] at hk ⊢
        exact (mul_eq_zero.1 (n1 k).2.2).resolve_right hk
    · exact ⟨Y1, h1, d1, n1, by omega⟩
  obtain ⟨Y2, h2, d2, n2, c2⟩ := step
  have c1 : 1 ≤ cnt (fun k => decide (Y2 2 k ≠ 0)) := by
    refine cnt_pos _ ?_
    by_contra hn
    have hz : ∀ k, Y2 2 k = 0 := fun k => by
      by_contra h0; exact hn ⟨k, by simpa using h0⟩
    have hs := h2.1 2
    rw [Fin.sum_univ_four, hz 0, hz 1, hz 2, hz 3] at hs
    norm_num at hs
  obtain ⟨σ, hσ⟩ := sort_supp _ c1 c2
  generalize hbd : cnt (fun k => decide (Y2 2 k ≠ 0)) = b at c1 c2 hσ
  have hb : b ∈ ([1, 2] : List ℕ) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have he1 : ∀ k : Fin 4, |(fun _ => (1 : ℝ)) k| = 1 := fun k => by simp
  set Y3 := colMove σ (fun _ => 1) Y2
  have hY3 : ∀ r k, Y3 r k = Y2 r (σ k) := fun r k => by simp [Y3, colMove]
  refine ⟨Y3, b, hb, mask fun k => decide (Y3 0 k < 0), by unfold mask; split_ifs <;> omega,
    mask fun k => decide (Y3 1 k < 0), by unfold mask; split_ifs <;> omega, colMove_good h2 σ he1,
    by rw [colMove_det σ he1, d2], fun r k => ?_⟩
  obtain ⟨sb1, sb2⟩ := supp910_bits b hb k
  have hk := hσ k
  fin_cases r
  · show ((15 : ℕ).testBit k = false → Y3 0 k = 0) ∧ ((mask fun k => decide (Y3 0 k < 0)).testBit k = true →
      Y3 0 k ≤ 0) ∧ ((mask fun k => decide (Y3 0 k < 0)).testBit k = false → 0 ≤ Y3 0 k)
    rw [mask_bit, t15]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => absurd h (by decide), le_of_lt, id⟩
  · show ((15 : ℕ).testBit k = false → Y3 1 k = 0) ∧ ((mask fun k => decide (Y3 1 k < 0)).testBit k = true →
      Y3 1 k ≤ 0) ∧ ((mask fun k => decide (Y3 1 k < 0)).testBit k = false → 0 ≤ Y3 1 k)
    rw [mask_bit, t15]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => absurd h (by decide), le_of_lt, id⟩
  · show ((2 ^ b - 1 : ℕ).testBit k = false → Y3 2 k = 0) ∧ ((0 : ℕ).testBit k = true → Y3 2 k ≤ 0) ∧
      ((0 : ℕ).testBit k = false → 0 ≤ Y3 2 k)
    rw [sb1, Nat.zero_testBit, hY3]
    refine ⟨fun hn => ?_, fun h => absurd h (by decide), fun _ => (n2 _).1⟩
    rw [← hk] at hn; simpa using hn
  · show ((15 - (2 ^ b - 1) : ℕ).testBit k = false → Y3 3 k = 0) ∧ ((0 : ℕ).testBit k = true → Y3 3 k ≤ 0) ∧
      ((0 : ℕ).testBit k = false → 0 ≤ Y3 3 k)
    rw [sb2, Nat.zero_testBit, hY3]
    refine ⟨fun hn => ?_, fun h => absurd h (by decide), fun _ => (n2 _).2.1⟩
    rw [Bool.not_eq_false', ← hk] at hn
    have h0 : Y2 2 (σ k) ≠ 0 := by simpa using hn
    exact (mul_eq_zero.1 (n2 (σ k)).2.2).resolve_left h0

/-! ## The data and the proposition -/

lemma prob910_snd (T : List (List ℤ)) (th : ℤ) (c : List ℕ) :
    (prob910 T th c).2 = initBox (supp910 (c.getD 0 1)) := rfl

lemma initOK_of {x : ℕ} (h : x = 1 ∨ x = 2) (h1 : initOK (supp910 1) = true) (h2 : initOK (supp910 2) = true) :
    initOK (supp910 x) = true := by
  rcases h with rfl | rfl
  exacts [h1, h2]

theorem supp910_lt : ∀ b ∈ ([1, 2] : List ℕ), ∀ r < 4, (supp910 b).getD r 0 < 16 := by decide

/-- The data of strata 9, 10: `p = 4`, the tests in `4Γ_s \ {0}`, the vectors `(0, 0, ½, ±½)` of Lemma B-sign,
closure of the tests under the moves and the row swap, lengths and norms, the cases, and the initial boxes. -/
def D910 (s : Fin 39) (T : List (List ℤ)) (cs : List (List ℕ)) (gs : List Gen) : Prop :=
  stP s = 4 ∧ (T.all fun c => memOK s (toV c) && decide (toV c ≠ 0)) = true ∧
    memOK s ![0, 0, 2, 2] = true ∧ memOK s ![0, 0, 2, -2] = true ∧ closedGens T gs = true ∧
    closedRow T (Equiv.swap 2 3) one4 = true ∧
    (T.all fun c => decide (c.length = 4) &&
      decide (|c.getD 0 0| + |c.getD 1 0| + |c.getD 2 0| + |c.getD 3 0| ≤ 10)) = true ∧
    (cs.all fun c => decide (c.getD 0 1 = 1 ∨ c.getD 0 1 = 2) && decide (c.getD 1 0 < 16) &&
      decide (c.getD 2 0 < 16)) = true ∧ initOK (supp910 1) = true ∧ initOK (supp910 2) = true

theorem d910_9 : D910 9 tests9 cases9 gens9 := by unfold D910; decide +kernel

theorem d910_10 : D910 10 tests10 cases10 gens10 := by unfold D910; decide +kernel

/-- A frame with frame lattice `Γ_s`, `s ∈ {9, 10}`, and the run fact give `|det Y| > 81/25`. -/
theorem s910_det {s : Fin 39} {T : List (List ℤ)} {cs : List (List ℕ)} {gs : List Gen}
    {ws : List (ℕ × List ℕ)} (hD : D910 s T cs gs) (hW : wordsOK gs cs ws = true)
    {B Y : Mat} (hB : Admissible B) (hY : IsFrame B Y) (he : frameLat B Y = stratumLat s)
    (hrun : (cs.all fun c => (runOne (prob910 T 81 c)).1) = true) : 4 * (81 / 100) < |Y.det| := by
  obtain ⟨hp, hT, m1, m2, hgs, hsw, hN, hcs, hI1, hI2⟩ := hD
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT hN hcs hrun
  have hG : GoodT T 4 Y := ⟨fun r => (hY.2 r).2, fun c hc => by
    have := passes_of_frame hB hY he (hT c hc).1 (hT c hc).2; rwa [hp] at this⟩
  have hd : ∀ k, Y 2 k * Y 3 k = 0 := by
    have hc := (show (stP s : ℝ)⁻¹ • toR ![0, 0, 2, 2] ∈ frameLat B Y by rw [he]; exact memOK_sound m1)
    have hd' := (show (stP s : ℝ)⁻¹ • toR ![0, 0, 2, -2] ∈ frameLat B Y by rw [he]; exact memOK_sound m2)
    intro k
    refine B_disjoint hB hY hc ?_ hd' ?_ (i := 2) (j := 3) ?_ ?_ k <;>
      simp [hp, l1, Fin.sum_univ_four, toR] <;> norm_num
  obtain ⟨Y1, b, hb, a, ha, a', ha', hG1, hd1, hP1⟩ := reduce910 hG hsw hd
  -- the word of the start triple
  have hi : (b - 1) * 256 + a * 16 + a' < 512 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> omega
  simp only [wordsOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hW
  obtain ⟨hj, hm⟩ := hW _ hi
  have e3 : [((b - 1) * 256 + a * 16 + a') / 256 + 1, ((b - 1) * 256 + a * 16 + a') / 16 % 16,
      ((b - 1) * 256 + a * 16 + a') % 16] = [b, a, a'] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;>
      simp only [List.cons.injEq, and_true] <;> omega
  rw [e3] at hm
  set e := ws.getD ((b - 1) * 256 + a * 16 + a') (0, [])
  obtain ⟨hP2, hG2, hd2⟩ := word_sound (p := 4) hgs e.2 hP1 hG1
  set c := cs.getD e.1 []
  have hc : c ∈ cs := by simp only [c, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨hS, hSp⟩ := patOf_sound (matchB_sound hm hP2)
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hcs c hc
  rw [← hd1, ← hd2]
  have key := search_sound (P := (prob910 T 81 c).1) (tests := T) (X := applyM gs e.2 Y1)
    (l := (prob910 T 81 c).2) (f := 1000) (n := 0) hG2.1 hS hSp
    (fun r hr => supp910_lt _ (by rcases hc1 with h | h <;> rw [h] <;> decide) r hr)
    (fun r hr => by
      show [c.getD 1 0, c.getD 2 0, 0, 0].getD r 0 < 16
      interval_cases r
      exacts [hc2, hc3, Nat.zero_lt_succ _, Nat.zero_lt_succ _])
    (fun c hc => by
      have := (hN c hc).2
      simp only [prob910, mkProb, Fin.sum_univ_four]
      have e : ∀ x : ℤ, |(x : ℝ)| = ((|x| : ℤ) : ℝ) := fun x => (Int.cast_abs).symm
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, e]
      exact_mod_cast this)
    rfl (fun c hc => (hN c hc).1)
    (fun c hc => by
      have := hG2.2 c hc
      have e4 : ((prob910 T 81 (cs.getD e.1 [])).1.idx : ℝ) = 4 := by
        show ((4 : ℤ) : ℝ) = 4; norm_num
      rw [e4]; unfold tv toV at this; linarith)
    (by
      have hI := initOK_of hc1 hI1 hI2
      have hl := inv_initBox hI hG2.1 hSp
      rw [← prob910_snd T 81 c] at hl
      exact hl)
    (hrun c hc)
  simp only [prob910, mkProb] at key
  push_cast at key
  linarith

/-- **Proposition D2-masses, strata 9 and 10** [Lean, from the run facts `fact9`, `fact10`]. -/
theorem prop_D2_s910 {B X : Mat} {s : Fin 39} (hs : s = 9 ∨ s = 10) (hB : Admissible B) (hX : IsFrame B X)
    (hst : InStratum B X s) (h9 : fact9 = true) (h10 : fact10 = true) : 81 / 100 < |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hd := abs_det_frame hB.1 hY he
  have hp : stP s = 4 := by rcases hs with rfl | rfl <;> rfl
  have : 4 * (81 / 100 : ℝ) < |Y.det| := by
    rcases hs with rfl | rfl
    · exact s910_det d910_9 words_ok9 hB hY he h9
    · exact s910_det d910_10 words_ok10 hB hY he h10
  rw [hd, hp] at this
  push_cast at this
  linarith

end CrossPolytope

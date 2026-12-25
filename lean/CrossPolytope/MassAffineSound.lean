import Mathlib
import CrossPolytope.MassSound
import CrossPolytope.MassAffineAlg

/-!
# Soundness of the search with cut tests and the affine rule (paper v1n §5.6, Lemma D2-affine)

* `RuleOK R Y`: some choice of `R` satisfies (D2-sigma) at `Y`; `mkRule` of a test (`mkRule_ok`) and `mkCut` of a
  cut test (`mkCut_ok`) satisfy it.
* `propagateA_sound`: propagation keeps the box valid and every recorded unique choice satisfies (D2-unique) at `Y`.
* `visitA_sound`: Lemma D2-tree for `visitA` with a sound extra rule.
* `affine14_sound`: Lemma D2-affine (the rule `affine14`) is sound.
-/

open Finset

namespace MassBox

variable {Y : Matrix (Fin 4) (Fin 4) ℝ}

/-! ## Rules with a valid choice -/

/-- A choice `16 r + o_r` with `Σ_r w_r M_r(o_r) ≤ budget` (the inequality (D2-unique)). -/
def ChoiceOK (R : Rule) (ch : List ℕ) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ o : ℕ → ℕ, (∀ r < 4, o r < 16) ∧ ch = (List.range 4).map (fun r => 16 * r + o r) ∧
    ∑ r : Fin 4, (R.w.getD r 0 : ℝ) * M Y r (o r) ≤ R.budget

/-- Nonnegative weights and a choice satisfying (D2-sigma) at `Y`. -/
def RuleOK (R : Rule) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  R.w.length = 4 ∧ (∀ r < 4, 0 ≤ R.w.getD r 0) ∧ ∃ ch ∈ R.choices, ChoiceOK R ch Y

lemma w4 {R : Rule} (hR : R.w.length = 4) : ∃ a b c d, R.w = [a, b, c, d] := by
  match h : R.w, hR with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

lemma slk_ok {R : Rule} {ch : List ℕ} {l : Array Int} (h : Inv Y l) (hR : RuleOK R Y) (hc : ChoiceOK R ch Y) :
    ∑ r : Fin 4, (R.w.getD r 0 : ℝ) * (M Y r (hc.choose r) - g l (16 * r + hc.choose r)) ≤
      ((slk R.w R.budget l ch : ℤ) : ℝ) := by
  obtain ⟨ho, hch, hle⟩ := hc.choose_spec
  set o := hc.choose
  obtain ⟨a, b, c, d, hw⟩ := w4 hR.1
  have : ((dotI R.w (ch.map (g l)) : ℤ) : ℝ) = ∑ r : Fin 4, (R.w.getD r 0 : ℝ) * g l (16 * r + o r) := by
    rw [hw, hch, range4]; simp [dotI, Fin.sum_univ_four]; ring
  simp only [slk]; push_cast; rw [this]
  have : ∑ r : Fin 4, (R.w.getD r 0 : ℝ) * (M Y r (o r) - g l (16 * r + o r)) =
      ∑ r : Fin 4, (R.w.getD r 0 : ℝ) * M Y r (o r) - ∑ r : Fin 4, (R.w.getD r 0 : ℝ) * g l (16 * r + o r) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
  linarith

lemma terms_nonneg {R : Rule} {ch : List ℕ} {l : Array Int} (h : Inv Y l) (hR : RuleOK R Y)
    (hc : ChoiceOK R ch Y) (r : Fin 4) :
    0 ≤ (R.w.getD r 0 : ℝ) * (M Y r (hc.choose r) - g l (16 * r + hc.choose r)) := by
  have := lo_le h r (hc.choose_spec.1 r r.2)
  have : (0 : ℝ) ≤ R.w.getD r 0 := by exact_mod_cast hR.2.1 r r.2
  nlinarith

/-- Scanning a valid rule: not empty, and a unique survivor is valid. -/
lemma scan_ok {R : Rule} {l : Array Int} (h : Inv Y l) (hR : RuleOK R Y) :
    scan R.w R.budget l R.choices .zero ≠ .zero ∧
      ∀ ch left, scan R.w R.budget l R.choices .zero = .one ch left → ChoiceOK R ch Y ∧ left = slk R.w R.budget l ch := by
  obtain ⟨ch0, hmem, hc⟩ := hR.2.2
  have h0 : (0 : ℝ) ≤ ((slk R.w R.budget l ch0 : ℤ) : ℝ) :=
    (Finset.sum_nonneg fun r _ => terms_nonneg h hR hc r).trans (slk_ok h hR hc)
  have h0' : 0 ≤ slk R.w R.budget l ch0 := by exact_mod_cast h0
  refine ⟨fun hz => absurd h0' (not_le.mpr ((scan_zero _ _ _ _ _ hz).2 ch0 hmem)), fun ch left hs => ?_⟩
  obtain ⟨hl, hu⟩ := scan_one _ _ _ _ _ _ hs
  rw [← hu ch0 hmem h0']
  exact ⟨hc, by rw [hl, hu ch0 hmem h0']⟩

/-- Raising after a unique valid choice keeps the box valid. -/
lemma raise_ok (hN : RowN Y) {R : Rule} {ch : List ℕ} {l : Array Int} (h : Inv Y l) (hR : RuleOK R Y)
    (hc : ChoiceOK R ch Y) (bb : Bool) :
    Inv Y (raiseOne (slk R.w R.budget l ch) R.w ch (l, bb)).1 ∧ Le l (raiseOne (slk R.w R.budget l ch) R.w ch (l, bb)).1 := by
  refine raiseOne_sound hN l _ R.w ch ?_ l bb h (Le.refl l)
  have hs := slk_ok h hR hc
  have ht := terms_nonneg h hR hc
  generalize slk R.w R.budget l ch = S at hs ⊢
  obtain ⟨ho, hch, -⟩ := hc.choose_spec
  set o := hc.choose
  obtain ⟨a, b, c, d, hw⟩ := w4 hR.1
  have hw0 := hR.2.1
  intro w i hwi
  rw [hw, hch, range4] at hwi
  rw [Fin.sum_univ_four] at hs
  have t0 := ht 0; have t1 := ht 1; have t2 := ht 2; have t3 := ht 3
  simp only [hw, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, Fin.isValue] at hs t0 t1 t2 t3 hw0
  have hw0' := fun r hr => hw0 r hr
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at hwi
  have m : ∀ r : Fin 4, Mi Y (16 * r + o r) = M Y r (o r) := fun r => Mi_row Y r (ho r r.2)
  have m0 := m 0; have m1 := m 1; have m2 := m 2; have m3 := m 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl] at m0 m1 m2 m3
  have o0 := ho 0 (by norm_num); have o1 := ho 1 (by norm_num); have o2 := ho 2 (by norm_num)
  have o3 := ho 3 (by norm_num)
  have a0 := hw0 0 (by norm_num); have b0 := hw0 1 (by norm_num); have c0 := hw0 2 (by norm_num)
  have d0 := hw0 3 (by norm_num)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at a0 b0 c0 d0
  rcases hwi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine (eq_or_ne _ 0).elim Or.inl fun hne => Or.inr ⟨lt_of_le_of_ne (by assumption) (Ne.symm hne), by omega, ?_⟩
    first | rw [m0] | rw [m1] | rw [m2] | rw [m3]
    linarith

/-! ## The two kinds of rules -/

lemma sum4 (f : Fin 4 → ℝ) : ∑ r : Fin 4, f r = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- A test `c` with `‖cY‖ ≥ pN` gives a valid rule `mkRule c`. -/
theorem mkRule_ok (hN : RowN Y) {signs support : List ℕ} (hs : SignOK signs Y) (hp : SuppOK support Y)
    (hsp : ∀ r < 4, support.getD r 0 < 16) {idx : ℤ} {c : List ℤ} (hc : c.length = 4) (ht : Passes idx c Y) :
    RuleOK (mkRule idx signs support c) Y := by
  obtain ⟨σ, hσ, hle⟩ := exists_sigma Y hN signs support hs hp idx c ht
  set o : ℕ → ℕ := fun r => oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) σ with ho_def
  have ho : ∀ r < 4, o r < 16 := fun r hr => lt_of_le_of_lt Nat.and_le_right (hsp r hr)
  obtain ⟨a, b, d, e, rfl⟩ : ∃ a b d e, c = [a, b, d, e] := by
    match c, hc with | [a, b, d, e], _ => exact ⟨a, b, d, e, rfl⟩
  have hw : (mkRule idx signs support [a, b, d, e]).w = [iabs a, iabs b, iabs d, iabs e] := rfl
  have hbud : ((mkRule idx signs support [a, b, d, e]).budget : ℝ) * 2 =
      (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)| + |(e : ℝ)|) * NN - idx * NN := by
    have : (mkRule idx signs support [a, b, d, e]).budget =
        NN * ([iabs a, iabs b, iabs d, iabs e].foldl (· + ·) 0 - idx) / 2 := rfl
    rw [this, NN_half]; simp only [List.foldl_cons, List.foldl_nil, zero_add]
    push_cast [iabs_cast]; unfold NN; push_cast; ring
  have hle' : 2 * (|(a : ℝ)| * M Y 0 (o 0) + |(b : ℝ)| * M Y 1 (o 1) + |(d : ℝ)| * M Y 2 (o 2) +
      |(e : ℝ)| * M Y 3 (o 3)) ≤ (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)| + |(e : ℝ)|) * NN - idx * NN := by
    simpa [Fin.sum_univ_four, ho_def, add_mul] using hle
  refine ⟨by rw [hw]; rfl, fun r hr => ?_, (List.range 4).map fun r => 16 * r + o r, ?_, o, ho, rfl, ?_⟩
  · rw [hw]; interval_cases r <;> simp [iabs] <;> split_ifs <;> omega
  · -- the choice of the true `σ` is not filtered out
    have hMs : ∀ r : Fin 4, 0 ≤ M Y r (o r) := fun r => M_nonneg Y r _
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
    rw [← @Int.cast_le ℝ, NN_half]
    push_cast [iabs_cast] at k0 k1 k2 k3 ⊢
    have hNN : (NN : ℝ) = 8388608 := by unfold NN; norm_num
    rw [hNN] at k0 k1 k2 k3 hle' ⊢
    have : ∀ r : Fin 4, o r = oppMask (signs.getD r 0) (support.getD r 0) (([a, b, d, e] : List ℤ).getD r 0) σ :=
      fun r => rfl
    linarith
  · rw [sum4, hw]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      List.getD_cons_zero, List.getD_cons_succ]
    push_cast [iabs_cast]
    linarith

/-- The cut test `(c, {σ})`: `σ · (cY) ≥ pN`. -/
def CutPasses (idx : ℤ) (c : List ℤ) (σ : ℕ) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (idx : ℝ) * NN ≤ ∑ j : Fin 4, sgn σ j * ∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j

/-- A cut test gives a valid rule `mkCut c σ`. -/
theorem mkCut_ok (hN : RowN Y) {signs : List ℕ} (hs : SignOK signs Y) {idx : ℤ} {c : List ℤ} (hc : c.length = 4)
    {σ : ℕ} (ht : CutPasses idx c σ Y) : RuleOK (mkCut idx signs c σ) Y := by
  have hp : SuppOK [15, 15, 15, 15] Y := fun r j hb => by
    exfalso; fin_cases r <;> fin_cases j <;> simp at hb <;> exact absurd hb (by decide)
  have hid := sigma_id Y hN signs [15, 15, 15, 15] hs hp c σ
  have h15 : ∀ r : Fin 4, ([15, 15, 15, 15] : List ℕ).getD r 0 = 15 := by intro r; fin_cases r <;> rfl
  simp only [h15] at hid
  obtain ⟨a, b, d, e, rfl⟩ : ∃ a b d e, c = [a, b, d, e] := by
    match c, hc with | [a, b, d, e], _ => exact ⟨a, b, d, e, rfl⟩
  have hw : (mkCut idx signs [a, b, d, e] σ).w = [iabs a, iabs b, iabs d, iabs e] := rfl
  set o : ℕ → ℕ := fun r => oppMask (signs.getD r 0) 15 (([a, b, d, e] : List ℤ).getD r 0) σ with ho_def
  have ho : ∀ r < 4, o r < 16 := fun r _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)
  refine ⟨by rw [hw]; rfl, fun r hr => ?_, (List.range 4).map fun r => 16 * r + o r, List.mem_singleton_self _,
    o, ho, rfl, ?_⟩
  · rw [hw]; interval_cases r <;> simp [iabs] <;> split_ifs <;> omega
  · have hbud : ((mkCut idx signs [a, b, d, e] σ).budget : ℝ) * 2 =
        (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)| + |(e : ℝ)|) * NN - idx * NN := by
      have : (mkCut idx signs [a, b, d, e] σ).budget =
          NN * ([iabs a, iabs b, iabs d, iabs e].foldl (· + ·) 0 - idx) / 2 := rfl
      rw [this, NN_half]; simp only [List.foldl_cons, List.foldl_nil, zero_add]
      push_cast [iabs_cast]; unfold NN; push_cast; ring
    unfold CutPasses at ht
    rw [sum4, hw]
    simp only [Fin.sum_univ_four] at hid ht
    simp only [ho_def, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      List.getD_cons_zero, List.getD_cons_succ] at hid ht ⊢
    push_cast [iabs_cast]
    linarith

/-! ## Propagation with the record of unique choices -/

/-- Every recorded choice is valid for the rule of its index. -/
def ActOK (rules : List Rule) (act : Array (Option (List ℕ))) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ r ch, act.getD r none = some ch → ∃ R, rules[r]? = some R ∧ ChoiceOK R ch Y

lemma getD_set {α : Type*} (a : Array α) (i k : ℕ) (v d : α) :
    (a.setIfInBounds i v).getD k d = if i = k ∧ i < a.size then v else a.getD k d := by
  by_cases h : i < a.size
  · by_cases hk : i = k
    · subst hk; simp [Array.getD, h]
    · simp only [hk, false_and, if_false, Array.getD, Array.size_setIfInBounds]
      split_ifs <;> simp_all [Array.getElem_setIfInBounds_ne]
  · simp [h, Array.setIfInBounds, Array.getD]

lemma actOK_init (rules : List Rule) (n : ℕ) : ActOK rules (Array.replicate n none) Y := by
  intro r ch h
  simp [Array.getD] at h

lemma rulesStepA_sound (hN : RowN Y) (rules : List Rule) (hok : ∀ R ∈ rules, RuleOK R Y) :
    ∀ (rs : List Rule) (k : ℕ), rules.drop k = rs → ∀ (l : Array Int) (bb : Bool) act, Inv Y l → ActOK rules act Y →
      ∃ l' bb' act', rulesStepA k rs (l, bb) act = some (l', bb', act') ∧ Inv Y l' ∧ ActOK rules act' Y
  | [], _, _, l, bb, act, h, ha => ⟨l, bb, act, rfl, h, ha⟩
  | R :: rs, k, hd, l, bb, act, h, ha => by
    have hk : rules[k]? = some R := by rw [← List.head?_drop, hd]; rfl
    have hd' : rules.drop (k + 1) = rs := by rw [← List.tail_drop, hd]; rfl
    have hR : RuleOK R Y := hok R (List.mem_of_getElem? hk)
    obtain ⟨hnz, hone⟩ := scan_ok (l := l) h hR
    simp only [rulesStepA]
    rcases hs : scan R.w R.budget l R.choices .zero with _ | ⟨ch, left⟩ | _
    · exact absurd hs hnz
    · obtain ⟨hc, rfl⟩ := hone ch left hs
      obtain ⟨h1, -⟩ := raise_ok hN h hR hc bb
      refine rulesStepA_sound hN rules hok rs (k + 1) hd' _ _ _ h1 ?_
      intro r ch' hr
      rw [getD_set] at hr
      split_ifs at hr with he
      · obtain ⟨rfl, -⟩ := he; cases hr; exact ⟨R, hk, hc⟩
      · exact ha r ch' hr
    · exact rulesStepA_sound hN rules hok rs (k + 1) hd' l bb act h ha

/-- The hypotheses on `Y` for a problem with arbitrary valid rules. -/
structure HypA (P : MProb) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  rowN : RowN Y
  sign : SignOK P.signs Y
  signs16 : ∀ r < 4, P.signs.getD r 0 < 16
  ok : ∀ R ∈ P.rules, RuleOK R Y
  pass : ∀ R ∈ P.rules, Passes P.idx R.c Y
  norm : ∀ R ∈ P.rules, ∑ r : Fin 4, |(R.c.getD r 0 : ℝ)| ≤ P.maxNorm

lemma propagateA_sound {P : MProb} (H : HypA P Y) :
    ∀ (k : ℕ) (l : Array Int) act, Inv Y l → ActOK P.rules act Y →
      ∃ l' act', propagateA P.rules k l act = some (l', act') ∧ Inv Y l' ∧ ActOK P.rules act' Y
  | 0, l, act, h, ha => by
    obtain ⟨l', e, h', -⟩ := tightenAll_sound H.rowN h
    exact ⟨l', act, by simp [propagateA, e], h', ha⟩
  | k + 1, l, act, h, ha => by
    obtain ⟨l1, e1, h1, -⟩ := tightenAll_sound H.rowN h
    obtain ⟨l2, bb, act2, e2, h2, ha2⟩ := rulesStepA_sound H.rowN P.rules H.ok P.rules 0 rfl l1 false act h1 ha
    simp only [propagateA, e1, e2]
    split_ifs
    · exact propagateA_sound H k l2 act2 h2 ha2
    · exact ⟨l2, act2, rfl, h2, ha2⟩

/-! ## Lemma D2-tree for `visitA` -/

lemma aboveA_sound {P : MProb} (H : HypA P Y) {l : Array Int} (h : Inv Y l) (ha : above P l = true) : Big Y P := by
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

theorem finalBA_sound {P : MProb} (H : HypA P Y) {l : Array Int} (h : Inv Y l)
    (hw : ∀ r j : Fin 4, NN - g l (16 * r + 2 ^ (j : ℕ)) - g l ((16 * r + 2 ^ (j : ℕ)) ^^^ 15) ≤ 1) :
    finalB P l = false := by
  rw [Bool.eq_false_iff]
  intro hf
  simp only [finalB, List.any_eq_true, decide_eq_true_eq] at hf
  obtain ⟨R, hR, hlt⟩ := hf
  set c := R.c
  set F : ℕ → ℤ := fun bit => iabs (((List.range 4).map fun r =>
    (if (P.signs.getD r 0) &&& bit = 0 then c.getD r 0 else -c.getD r 0) * g l (16 * r + bit)).foldl (· + ·) 0) +
      P.maxNorm with hF
  have hu : (([1, 2, 4, 8] : List ℕ).map F).foldl (· + ·) 0 = F 1 + F 2 + F 4 + F 8 := by simp
  rw [hu] at hlt
  have col : ∀ j : Fin 4, |∑ r : Fin 4, (c.getD r 0 : ℝ) * Y r j| ≤ (F (2 ^ (j : ℕ)) : ℝ) := by
    intro j
    have := col_bound H.rowN H.sign H.signs16 h hw c j
    simp only [hF]; push_cast [iabs_cast]
    linarith [H.norm R hR]
  have c0 := col 0; have c1 := col 1; have c2 := col 2; have c3 := col 3
  have hp := H.pass R hR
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

/-- **Lemma D2-tree** for `visitA`: with a sound extra rule `hook`, a closed search gives `θ p N⁴ < 1600 |det Y|`. -/
theorem visitA_sound {P : MProb} (H : HypA P Y) (hook : Array Int → Array (Option (List ℕ)) → Bool)
    (hh : ∀ l act, Inv Y l → ActOK P.rules act Y → hook l act = true → Big Y P) :
    ∀ (f : ℕ) (l : Array Int) (n : ℕ), (visitA P hook f l n).1 = true → Inv Y l → Big Y P
  | 0, l, n, hv, _ => by simp [visitA] at hv
  | f + 1, l, n, hv, h => by
    obtain ⟨l', act, e, h', ha⟩ := propagateA_sound H 5 l _ h (actOK_init P.rules P.rules.length)
    simp only [visitA, e] at hv
    split_ifs at hv with hab hk hw
    · exact aboveA_sound H h' hab
    · exact hh l' act h' ha hk
    · exfalso
      obtain ⟨hall, -⟩ := widest_spec l'
      have hw' : ∀ r j : Fin 4, NN - g l' (16 * r + 2 ^ (j : ℕ)) - g l' ((16 * r + 2 ^ (j : ℕ)) ^^^ 15) ≤ 1 :=
        fun r j => (hall _ (singles_mem r r.2 j j.2)).trans hw
      rw [finalBA_sound H h' hw'] at hv
      exact Bool.false_ne_true hv
    · obtain ⟨-, hsp⟩ := widest_spec l'
      have hpos : 0 < (widestOf l').1 := by omega
      obtain ⟨hmem, hwe⟩ := hsp hpos
      set i := (widestOf l').2
      set wd := (widestOf l').1
      have hi := singles_spec i hmem
      have hwd : wd = NN - g l' i - g l' (i ^^^ 15) := hwe
      have g0 := (h' i hi).1
      have g1 := (h' (i ^^^ 15) (xor15 i hi).2.2.1).1
      set mid := g l' i + wd / 2
      have hm0 : 0 ≤ mid := by have : 0 ≤ wd / 2 := Int.ediv_nonneg hpos.le (by norm_num); omega
      have hm1 : 0 ≤ NN - mid := by
        have : wd / 2 ≤ wd := Int.ediv_le_self _ hpos.le
        omega
      rcases hv1 : visitA P hook f (l'.setIfInBounds i mid) (n + 1) with ⟨b1, n1⟩
      rw [hv1] at hv
      cases b1
      · simp at hv
      simp only at hv
      by_cases hy : (mid : ℝ) ≤ Mi Y i
      · exact visitA_sound H hook hh f _ _ (by rw [hv1]) (inv_set h' hm0 hy)
      · refine visitA_sound H hook hh f _ _ hv (inv_set h' hm1 ?_)
        rw [Mi_xor H.rowN hi]; push_cast; linarith [not_le.mp hy]

/-! ## Lemma D2-affine: the rule `affine14` -/

lemma bit_iff (A j : ℕ) : ((A >>> j) &&& 1 = 1) ↔ A.testBit j = true := by
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (A >>> j) with h | h <;> simp [h]

/-- The sorting network sorts. -/
theorem sort_spec (G : ℕ → ℤ) :
    (sortRow G).1 < 4 ∧ (sortRow G).2.1 < 4 ∧ (sortRow G).2.2.1 < 4 ∧ (sortRow G).2.2.2 < 4 ∧
    (sortRow G).1 ≠ (sortRow G).2.1 ∧ (sortRow G).1 ≠ (sortRow G).2.2.1 ∧ (sortRow G).1 ≠ (sortRow G).2.2.2 ∧
    (sortRow G).2.1 ≠ (sortRow G).2.2.1 ∧ (sortRow G).2.1 ≠ (sortRow G).2.2.2 ∧ (sortRow G).2.2.1 ≠ (sortRow G).2.2.2 ∧
    G (sortRow G).1 ≤ G (sortRow G).2.1 ∧ G (sortRow G).2.1 ≤ G (sortRow G).2.2.1 ∧
    G (sortRow G).2.2.1 ≤ G (sortRow G).2.2.2 := by
  unfold sortRow
  simp only
  split_ifs <;> simp_all <;> omega

lemma sum_perm4 (f : ℕ → ℝ) {a b c d : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    ∑ j : Fin 4, f j = f a + f b + f c + f d := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first | (exfalso; omega) | ring

theorem pow_facts : ∀ a < 4, 2 ^ a < 16 ∧ 15 - 2 ^ a < 16 ∧ 2 ^ a ≤ 15 := by decide
theorem pow_pair : ∀ c < 4, ∀ d < 4, c ≠ d → 2 ^ c &&& 2 ^ d = 0 ∧ 2 ^ c + 2 ^ d < 16 := by decide

/-- Summation by parts along a sorted row: `Σ_j G_j y_j ≤ Σ_j G_j |Y_ij|`. -/
lemma sbp_row (hN : RowN Y) {l : Array Int} (h : Inv Y l) (G : ℕ → ℤ) (i : Fin 4) :
    ∑ j : Fin 4, (G j : ℝ) * (yRow l i (sortRow G) j : ℝ) ≤ ∑ j : Fin 4, (G j : ℝ) * |Y i j| := by
  obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4, h5, h6, o1, o2, o3⟩ := sort_spec G
  have hy : ∀ j, yRow l i (sortRow G) j = if j = (sortRow G).1 then NN - g l (16 * i + 15 - 2 ^ (sortRow G).1)
      else if j = (sortRow G).2.1 then g l (16 * i + 15 - 2 ^ (sortRow G).1) - g l (16 * i + 2 ^ (sortRow G).2.2.1 +
        2 ^ (sortRow G).2.2.2)
      else if j = (sortRow G).2.2.1 then g l (16 * i + 2 ^ (sortRow G).2.2.1 + 2 ^ (sortRow G).2.2.2) -
        g l (16 * i + 2 ^ (sortRow G).2.2.2)
      else if j = (sortRow G).2.2.2 then g l (16 * i + 2 ^ (sortRow G).2.2.2) else 0 := fun j => rfl
  set v : ℕ → ℝ := fun n => if hn : n < 4 then |Y i ⟨n, hn⟩| else 0 with hv
  have hvj : ∀ j : Fin 4, |Y i j| = v j := fun j => by simp [hv, j.2]
  have hvn : ∀ n (hn : n < 4), |Y i ⟨n, hn⟩| = v n := fun n hn => by simp [hv, hn]
  simp only [hvj]
  have hsum := hN i
  simp only [hvj] at hsum
  generalize sortRow G = o at ha hb hc hd h1 h2 h3 h4 h5 h6 o1 o2 o3 hy
  obtain ⟨a, b, c, d⟩ := o
  simp only at ha hb hc hd h1 h2 h3 h4 h5 h6 o1 o2 o3 hy ⊢
  rw [sum_perm4 (fun j => (G j : ℝ) * (yRow l i (a, b, c, d) j : ℝ)) ha hb hc hd h1 h2 h3 h4 h5 h6,
    sum_perm4 (fun j => (G j : ℝ) * v j) ha hb hc hd h1 h2 h3 h4 h5 h6]
  rw [sum_perm4 v ha hb hc hd h1 h2 h3 h4 h5 h6] at hsum
  simp only [hy, if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4),
    if_neg (Ne.symm h5), if_neg (Ne.symm h6)]
  -- the three lower bounds
  obtain ⟨pa, pa', pa''⟩ := pow_facts a ha
  obtain ⟨pd, -, -⟩ := pow_facts d hd
  obtain ⟨pcd, pcd'⟩ := pow_pair c hc d hd h6
  have eA : 16 * (i : ℕ) + 15 - 2 ^ a = 16 * i + (15 - 2 ^ a) := by omega
  have eB : 16 * (i : ℕ) + 2 ^ c + 2 ^ d = 16 * i + (2 ^ c + 2 ^ d) := by ring
  have lA := lo_le h i pa'; have lB := lo_le h i pcd'; have lC := lo_le h i pd
  rw [← eA] at lA; rw [← eB] at lB
  have mA := M_compl Y hN i pa
  rw [M_union Y i (pow_facts c hc).1 pd pcd] at lB
  have sa : M Y i (2 ^ a) = v a := (M_single (Y := Y) i ⟨a, ha⟩).trans (hvn a ha)
  have sc : M Y i (2 ^ c) = v c := (M_single (Y := Y) i ⟨c, hc⟩).trans (hvn c hc)
  have sd : M Y i (2 ^ d) = v d := (M_single (Y := Y) i ⟨d, hd⟩).trans (hvn d hd)
  rw [sc, sd] at lB; rw [sd] at lC; rw [sa] at mA
  have q1 : (0 : ℝ) ≤ ((G b : ℝ) - G a) * (v b + v c + v d - g l (16 * i + 15 - 2 ^ a)) :=
    mul_nonneg (by have : (G a : ℝ) ≤ G b := by exact_mod_cast o1
                   linarith) (by linarith)
  have q2 : (0 : ℝ) ≤ ((G c : ℝ) - G b) * (v c + v d - g l (16 * i + 2 ^ c + 2 ^ d)) :=
    mul_nonneg (by have : (G b : ℝ) ≤ G c := by exact_mod_cast o2
                   linarith) (by linarith)
  have q3 : (0 : ℝ) ≤ ((G d : ℝ) - G c) * (v d - g l (16 * i + 2 ^ d)) :=
    mul_nonneg (by have : (G c : ℝ) ≤ G d := by exact_mod_cast o3
                   linarith) (by linarith)
  have hva : (G a : ℝ) * v a = G a * (NN - v b - v c - v d) := by rw [← hsum]; ring
  push_cast
  nlinarith

lemma getD_rmap (f : ℕ → ℤ) {k : ℕ} (hk : k < 16) : ((Array.range 16).map f).getD k 0 = f k := by
  simp [Array.getD, hk]

lemma idx4 (i j : Fin 4) : 4 * (i : ℕ) + j < 16 ∧ (4 * (i : ℕ) + j) / 4 = i ∧ (4 * (i : ℕ) + j) % 4 = j := by omega

lemma sgE_abs {signs : List ℕ} (hs : SignOK signs Y) (i j : Fin 4) : (sgE signs i j : ℝ) * |Y i j| = Y i j := by
  unfold sgE
  have := hs i j
  by_cases hb : (signs.getD i 0).testBit j = true
  · rw [if_pos ((bit_iff _ _).mpr hb)]; rw [if_pos hb] at this; rw [abs_of_nonpos this]; push_cast; ring
  · rw [if_neg (fun h' => hb ((bit_iff _ _).mp h'))]; rw [if_neg hb] at this; rw [abs_of_nonneg this]; push_cast; ring

/-- The midpoint and the radius (Lemma D2-affine, units `1/256` of the frame). -/
lemma mid_bound (hN : RowN Y) {signs : List ℕ} (hs : SignOK signs Y) {l : Array Int} (h : Inv Y l) (i j : Fin 4) :
    |Y i j / DD - (at4 (midT signs l) i j : ℝ)| ≤ (at4 (epsT l) i j : ℝ) := by
  obtain ⟨hk, hk1, hk2⟩ := idx4 i j
  unfold at4 midT epsT
  rw [getD_rmap _ hk, getD_rmap _ hk, hk1, hk2]
  obtain ⟨u0, u1, u2⟩ := entry_iv hN h i j
  have v0 := (h _ (xor15 _ (idx_single i i.2 j j.2).1).2.2.1).1
  unfold loE hiE
  set u := g l (16 * i + 2 ^ (j : ℕ))
  set v := g l ((16 * i + 2 ^ (j : ℕ)) ^^^ 15)
  rw [Int.tdiv_eq_ediv_of_nonneg u0, Int.tdiv_eq_ediv_of_nonneg v0]
  have hDD : (DD : ℝ) = 16384 := by norm_num [DD]
  have hNN : (NN : ℝ) = 8388608 := by norm_num [NN]
  have hY0 := abs_nonneg (Y i j)
  push_cast at u2
  rw [hNN] at u2
  have huv : u + v ≤ 8388608 := by
    have : (u : ℝ) + v ≤ 8388608 := by linarith
    exact_mod_cast this
  have hl : 0 ≤ u / DD := Int.ediv_nonneg u0 (by norm_num [DD])
  have hm0 : 0 ≤ u / DD + (MM - v / DD) := by simp only [DD, MM] at *; omega
  have he0 : 0 ≤ MM - v / DD - u / DD + 1 := by simp only [DD, MM] at *; omega
  rw [Int.tdiv_eq_ediv_of_nonneg hm0, Int.tdiv_eq_ediv_of_nonneg he0]
  set lo := u / DD; set hi := MM - v / DD
  have k1 : DD * lo ≤ u := Int.mul_ediv_self_le (by norm_num [DD])
  have k2 : v - DD < DD * (v / DD) := by
    have := Int.lt_mul_ediv_self_add (x := v) (k := DD) (by norm_num [DD]); linarith
  have k2' : DD * (v / DD) ≤ v := Int.mul_ediv_self_le (by norm_num [DD])
  have r1 : (DD : ℝ) * lo ≤ |Y i j| := by
    have : ((DD * lo : ℤ) : ℝ) ≤ u := by exact_mod_cast k1
    push_cast at this; linarith
  have r2 : |Y i j| ≤ (DD : ℝ) * hi := by
    have : ((DD * (v / DD) : ℤ) : ℝ) ≤ v := by exact_mod_cast k2'
    simp only [hi]; push_cast at this ⊢
    have hM : (MM : ℝ) * DD = 8388608 := by norm_num [MM, DD]
    nlinarith
  set m := (lo + hi) / 2; set ε := (hi - lo + 1) / 2
  have a1 : hi - m ≤ ε := by simp only [m, ε]; omega
  have a2 : m - lo ≤ ε := by simp only [m, ε]; omega
  have a1' : (hi : ℝ) - m ≤ ε := by exact_mod_cast a1
  have a2' : (m : ℝ) - lo ≤ ε := by exact_mod_cast a2
  have z1 : (lo : ℝ) ≤ |Y i j| / DD := by rw [le_div_iff₀ (by rw [hDD]; norm_num)]; linarith
  have z2 : |Y i j| / DD ≤ (hi : ℝ) := by rw [div_le_iff₀ (by rw [hDD]; norm_num)]; linarith
  rw [← sgE_abs hs i j]
  have hsg : (sgE signs i j : ℝ) = 1 ∨ (sgE signs i j : ℝ) = -1 := by unfold sgE; split_ifs <;> simp
  push_cast
  rcases hsg with e | e <;> rw [e] <;> rw [abs_le] <;> constructor <;>
    first
    | (rw [show (1 : ℝ) * |Y i j| / DD - 1 * m = |Y i j| / DD - m by ring]; linarith)
    | (rw [show -1 * |Y i j| / DD - -1 * m = -( |Y i j| / DD - m) by ring]; linarith)

/-- `Σ_ij gg_ij |Y_ij|`. -/
noncomputable def Sg (Y : Matrix (Fin 4) (Fin 4) ℝ) (gg : Array Int) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (gg.getD (4 * i + j) 0 : ℝ) * |Y i j|

lemma dotT_eq (a b : Array Int) :
    (dotT a b : ℝ) = ∑ i : Fin 4, ∑ j : Fin 4, (a.getD (4 * i + j) 0 : ℝ) * (b.getD (4 * i + j) 0 : ℝ) := by
  unfold dotT; simp [List.range_succ, Fin.sum_univ_four]; ring

/-- Summation by parts on the whole table. -/
lemma dotT_le (hN : RowN Y) {l : Array Int} (h : Inv Y l) (gg : Array Int) : (dotT gg (yT l gg) : ℝ) ≤ Sg Y gg := by
  rw [dotT_eq, Sg]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : ∀ j : Fin 4, ((yT l gg).getD (4 * i + j) 0 : ℝ) = (yRow l i (sortRow fun j => at4 gg i j) j : ℝ) := by
    intro j; obtain ⟨hk, hk1, hk2⟩ := idx4 i j; unfold yT; rw [getD_rmap _ hk, hk1, hk2]
  simp only [e]
  exact sbp_row hN h (fun j => at4 gg i j) i

/-- The column `j` of row `i` is in the mask of a recorded choice. -/
def inMb (ch : List ℕ) (i j : ℕ) : Bool := ((ch.getD i 0 % 16) >>> j) &&& 1 = 1

/-- The (nonpositive) slack of the inequality (D2-unique) of rule `r`, if recorded. -/
noncomputable def Tr (Y : Matrix (Fin 4) (Fin 4) ℝ) (rules : List Rule) (act : Array (Option (List ℕ))) (r : ℕ) : ℝ :=
  match act.getD r none with
  | none => 0
  | some ch => (∑ i : Fin 4, ∑ j : Fin 4, if inMb ch i j then ((rules.getD r ⟨[], [], 0, []⟩).w.getD i 0 : ℝ) * |Y i j|
      else 0) - (rules.getD r ⟨[], [], 0, []⟩).budget

lemma Tr_nonpos {rules : List Rule} {act : Array (Option (List ℕ))} (ha : ActOK rules act Y) (r : ℕ) :
    Tr Y rules act r ≤ 0 := by
  unfold Tr
  rcases hact : act.getD r none with _ | ch
  · simp
  · obtain ⟨R, hR, o, ho, hch, hle⟩ := ha r ch hact
    have hg : rules.getD r ⟨[], [], 0, []⟩ = R := by rw [List.getD_eq_getElem?_getD, hR]; rfl
    simp only [hg]
    have hrow : ∀ i : Fin 4, (∑ j : Fin 4, if inMb ch i j then (R.w.getD i 0 : ℝ) * |Y i j| else 0) =
        (R.w.getD i 0 : ℝ) * M Y i (o i) := by
      intro i
      have hci : ch.getD i 0 % 16 = o i := by
        rw [hch, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
        have := ho i i.2; simp; omega
      rw [M, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [inMb, hci, decide_eq_true_eq, bit_iff]
      split_ifs <;> ring
    simp only [hrow]
    linarith

/-- The invariant of the multiplier rounds: `Σ g|Y| + D·const = B + Σ_r λ_r T_r`, `λ ≥ 0`. -/
def InvR (Y : Matrix (Fin 4) (Fin 4) ℝ) (rules : List Rule) (act : Array (Option (List ℕ))) (B : ℝ)
    (gg : Array Int) (c : Int) (lam : Array Int) : Prop :=
  lam.size = 14 ∧ (∀ r, 0 ≤ lam.getD r 0) ∧
    Sg Y gg + DD * c = B + ∑ r : Fin 14, (lam.getD r 0 : ℝ) * Tr Y rules act r

/-- One multiplier update `λ_r += δ` with `λ_r + δ ≥ 0` keeps the invariant. -/
lemma update_inv {rules : List Rule} {act : Array (Option (List ℕ))} {B : ℝ} {r : ℕ} (hr : r < 14) {ch : List ℕ}
    (hact : act.getD r none = some ch) {R : Rule} (hg : rules.getD r ⟨[], [], 0, []⟩ = R) (hdiv : DD ∣ R.budget)
    {gg : Array Int} {c : Int} {lam : Array Int} (δ : Int) (hδ0 : -lam.getD r 0 ≤ δ)
    (hI : InvR Y rules act B gg c lam) :
    InvR Y rules act B ((Array.range 16).map fun k => if inMb ch (k / 4) (k % 4) then
        gg.getD k 0 + R.w.getD (k / 4) 0 * δ else gg.getD k 0) (c - δ * R.budget.tdiv DD)
      (lam.setIfInBounds r (lam.getD r 0 + δ)) := by
  obtain ⟨hs, hl, he⟩ := hI
  refine ⟨by simp [hs], fun r' => ?_, ?_⟩
  · simp only [getD_set]; split_ifs
    · omega
    · exact hl r'
  have hS : Sg Y ((Array.range 16).map fun k => if inMb ch (k / 4) (k % 4) then
      gg.getD k 0 + R.w.getD (k / 4) 0 * δ else gg.getD k 0) = Sg Y gg + δ * (∑ i : Fin 4, ∑ j : Fin 4,
        if inMb ch i j then (R.w.getD i 0 : ℝ) * |Y i j| else 0) := by
    unfold Sg
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hk, hk1, hk2⟩ := idx4 i j
    rw [getD_rmap _ hk, hk1, hk2]
    split_ifs <;> push_cast <;> ring
  have hT : Tr Y rules act r = (∑ i : Fin 4, ∑ j : Fin 4, if inMb ch i j then (R.w.getD i 0 : ℝ) * |Y i j| else 0) -
      R.budget := by unfold Tr; rw [hact]; simp only [hg]
  have hc : (DD : ℝ) * ((c - δ * R.budget.tdiv DD : ℤ) : ℝ) = DD * c - δ * R.budget := by
    have h1 := Int.mul_tdiv_cancel' hdiv
    have : ((DD * R.budget.tdiv DD : ℤ) : ℝ) = R.budget := by exact_mod_cast h1
    push_cast at this ⊢; linear_combination (-(δ : ℝ)) * this
  have hL : ∑ r' : Fin 14, ((lam.setIfInBounds r (lam.getD r 0 + δ)).getD r' 0 : ℝ) * Tr Y rules act r' =
      ∑ r' : Fin 14, (lam.getD r' 0 : ℝ) * Tr Y rules act r' + δ * Tr Y rules act r := by
    have : ∀ r' : Fin 14, ((lam.setIfInBounds r (lam.getD r 0 + δ)).getD r' 0 : ℝ) * Tr Y rules act r' =
        (lam.getD r' 0 : ℝ) * Tr Y rules act r' + if (⟨r, hr⟩ : Fin 14) = r' then δ * Tr Y rules act r else 0 := by
      intro r'
      rw [getD_set]
      by_cases hrr : (⟨r, hr⟩ : Fin 14) = r'
      · subst hrr; simp [hs, hr]; ring
      · have : ¬ (r = (r' : ℕ) ∧ r < lam.size) := fun h' => hrr (Fin.ext h'.1)
        rw [if_neg this, if_neg hrr]; ring
    rw [Finset.sum_congr rfl fun r' _ => this r', Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  rw [hS, hc, hL, hT]
  linarith

lemma stepRule_inv {rules : List Rule} {act : Array (Option (List ℕ))} (ha : ActOK rules act Y)
    (hb : ∀ R ∈ rules, DD ∣ R.budget) {B : ℝ} (y : Array Int) {r : ℕ} (hr : r < 14) {gg : Array Int} {c : Int}
    {lam : Array Int} (bb : Bool) (hI : InvR Y rules act B gg c lam) :
    InvR Y rules act B (stepRule rules act y r (gg, c, lam, bb)).1 (stepRule rules act y r (gg, c, lam, bb)).2.1
      (stepRule rules act y r (gg, c, lam, bb)).2.2.1 := by
  unfold stepRule
  dsimp only
  rcases hact : act.getD r none with _ | ch
  · exact hI
  obtain ⟨R, hR, -⟩ := ha r ch hact
  have hg : rules.getD r ⟨[], [], 0, []⟩ = R := by rw [List.getD_eq_getElem?_getD, hR]; rfl
  have hdiv := hb R (List.mem_of_getElem? hR)
  simp only [hg]
  split_ifs <;> first | exact hI | exact update_inv hr hact hg hdiv _ (le_max_left _ _) hI

lemma fold_inv {rules : List Rule} {act : Array (Option (List ℕ))} (ha : ActOK rules act Y)
    (hb : ∀ R ∈ rules, DD ∣ R.budget) {B : ℝ} (y : Array Int) :
    ∀ (L : List ℕ), (∀ r ∈ L, r < 14) → ∀ (gg : Array Int) (c : Int) (lam : Array Int) (bb : Bool),
      InvR Y rules act B gg c lam →
      InvR Y rules act B (L.foldl (fun s r => stepRule rules act y r s) (gg, c, lam, bb)).1
        (L.foldl (fun s r => stepRule rules act y r s) (gg, c, lam, bb)).2.1
        (L.foldl (fun s r => stepRule rules act y r s) (gg, c, lam, bb)).2.2.1
  | [], _, gg, c, lam, bb, hI => hI
  | r :: L, hL, gg, c, lam, bb, hI => by
    have h1 := stepRule_inv ha hb y (hL r (List.mem_cons_self ..)) bb hI
    rw [List.foldl_cons]
    exact fold_inv ha hb y L (fun r' h' => hL r' (List.mem_cons_of_mem _ h')) _ _ _ _ h1

/-- The multiplier rounds: a positive round shows `0 < B`. -/
lemma rounds_sound (hN : RowN Y) {rules : List Rule} {act : Array (Option (List ℕ))} (ha : ActOK rules act Y)
    (hb : ∀ R ∈ rules, DD ∣ R.budget) {l : Array Int} (h : Inv Y l) {B : ℝ} :
    ∀ (k : ℕ) (gg : Array Int) (c : Int) (lam : Array Int), InvR Y rules act B gg c lam →
      rounds rules act l k gg c lam = true → 0 < B
  | 0, _, _, _, _, hr => by simp [rounds] at hr
  | k + 1, gg, c, lam, hI, hr => by
    unfold rounds at hr
    simp only at hr
    split_ifs at hr with hpos
    · obtain ⟨-, hl, he⟩ := hI
      have h1 : (0 : ℝ) < c * DD + dotT gg (yT l gg) := by exact_mod_cast hpos
      have h2 := dotT_le hN h gg
      have h3 : ∑ r : Fin 14, (lam.getD r 0 : ℝ) * Tr Y rules act r ≤ 0 :=
        Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hl r) (Tr_nonpos ha r)
      push_cast at h1
      linarith
    · have hI' := fold_inv ha hb (yT l gg) (List.range 14) (fun r h' => List.mem_range.mp h') gg c lam false hI
      rcases hf : (List.range 14).foldl (fun s r => stepRule rules act (yT l gg) r s) (gg, c, lam, false) with
        ⟨gg', c', lam', ch⟩
      rw [hf] at hI' hr
      simp only at hI' hr
      exact rounds_sound hN ha hb h k gg' c' lam' hI' hr

/-- The cofactor weights `h` of `affine14`, entrywise: `h_ij |Y_ij| = η cof(X)_ij Y_ij`. -/
lemma h_entry {signs : List ℕ} (hs : SignOK signs Y) (x : Array Int) (det0 : ℤ) (i j : Fin 4) :
    (((if det0 < 0 then ((Array.range 16).map fun k => cof x (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)).map (- ·)
      else (Array.range 16).map fun k => cof x (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)).getD (4 * i + j) 0 : ℤ) : ℝ) *
      |Y i j| = (if det0 < 0 then -1 else 1) * (cofG (fun a b => (at4 x a b : ℝ)) i j * Y i j) := by
  obtain ⟨hk, hk1, hk2⟩ := idx4 i j
  have e := sgE_abs hs i j
  have hc := cofG_cast (at4 x) i j
  have hv : ((Array.range 16).map fun k => cof x (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)).getD (4 * i + j) 0 =
      cof x i j * sgE signs i j := by rw [getD_rmap _ hk, hk1, hk2]
  have hm : ∀ a : Array Int, (a.map (- ·)).getD (4 * i + j) 0 = -(a.getD (4 * i + j) 0) := by
    intro a; simp only [Array.getD, Array.size_map, Array.getElem_map]; split_ifs <;> simp
  conv_rhs => rw [← e]
  split_ifs
  · rw [hm, hv, cof_eq]; push_cast; rw [hc]; ring
  · rw [hv, cof_eq]; push_cast; rw [hc]; ring

/-- **Lemma D2-affine** (the base inequality): with `η = sign det(X)`, `det = |det X|`, and the remainder bound,
`Σ h_ij |Y_ij| − D (3 det + err) ≤ D |det(Y/D)|`. -/
lemma affine_base (hN : RowN Y) {signs : List ℕ} (hs : SignOK signs Y) {l : Array Int} (h : Inv Y l) :
    Sg Y (if (List.range 4).foldl (fun acc j => acc + cof (midT signs l) 0 j * at4 (midT signs l) 0 j) 0 < 0 then
        ((Array.range 16).map fun k => cof (midT signs l) (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)).map (- ·)
      else (Array.range 16).map fun k => cof (midT signs l) (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)) -
      DD * ((3 * (if (List.range 4).foldl (fun acc j => acc + cof (midT signs l) 0 j * at4 (midT signs l) 0 j) 0 < 0
        then -(List.range 4).foldl (fun acc j => acc + cof (midT signs l) 0 j * at4 (midT signs l) 0 j) 0
        else (List.range 4).foldl (fun acc j => acc + cof (midT signs l) 0 j * at4 (midT signs l) 0 j) 0) +
          errT (midT signs l) (epsT l) : ℤ) : ℝ) ≤
      DD * |BoxSearch.det4 (Matrix.of fun i j : Fin 4 => Y i j / DD)| := by
  set x := midT signs l
  set det0 := (List.range 4).foldl (fun acc j => acc + cof x 0 j * at4 x 0 j) 0 with hd0
  set X : ℕ → ℕ → ℝ := fun a b => (at4 x a b : ℝ)
  set E : ℕ → ℕ → ℝ := fun a b => (at4 (epsT l) a b : ℝ)
  set Z : ℕ → ℕ → ℝ := fun a b => if hab : a < 4 ∧ b < 4 then Y ⟨a, hab.1⟩ ⟨b, hab.2⟩ / DD else 0
  have hD : ∀ a < 4, ∀ b < 4, |(fun a b => Z a b - X a b) a b| ≤ E a b := by
    intro a ha b hb
    simp only [Z, X, E, dif_pos (And.intro ha hb)]
    exact mid_bound hN hs h ⟨a, ha⟩ ⟨b, hb⟩
  have hex := det_expand X (fun a b => Z a b - X a b)
  have hZ : (Matrix.of fun i j : Fin 4 => X i j + (Z i j - X i j)) = Matrix.of fun i j : Fin 4 => Y i j / DD := by
    ext i j; simp [Z, i.2, j.2]
  rw [hZ, linT_sub, euler] at hex
  have hQ := qall_bound X hD
  rw [← errT_cast] at hQ
  have hdet0 : (det0 : ℝ) = BoxSearch.det4 (Matrix.of fun i j : Fin 4 => X i j) := by
    rw [hd0, ← row0]
    refine fold_cast' (by simp) fun j a => ?_
    push_cast; rw [cof_eq, cofG_cast]
  have hL : linT X Z = ∑ i : Fin 4, ∑ j : Fin 4, cofG X i j * (Y i j / DD) := by
    unfold linT; rw [fold2, zero_add]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [Z, i.2, j.2]
  have hSg : Sg Y (if det0 < 0 then ((Array.range 16).map fun k => cof x (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)).map
      (- ·) else (Array.range 16).map fun k => cof x (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)) =
      (if det0 < 0 then -1 else 1) * (DD * linT X Z) := by
    unfold Sg; simp only [h_entry hs x det0, hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (DD : ℝ) ≠ 0 := by norm_num [DD]
    field_simp
    ring
  rw [hSg]
  have hDD : (0 : ℝ) < DD := by norm_num [DD]
  set dZ := BoxSearch.det4 (Matrix.of fun i j : Fin 4 => Y i j / DD)
  set dX := BoxSearch.det4 (Matrix.of fun i j : Fin 4 => X i j)
  have h1 := le_abs_self dZ; have h2 := neg_abs_le dZ
  have q1 := le_abs_self (qall X fun a b => Z a b - X a b)
  have q2 := neg_abs_le (qall X fun a b => Z a b - X a b)
  split_ifs with hneg
  · push_cast; rw [hdet0]
    nlinarith
  · push_cast; rw [hdet0]
    nlinarith

lemma rounds_init (hN : RowN Y) {rules : List Rule} {act : Array (Option (List ℕ))} (ha : ActOK rules act Y)
    (hb : ∀ R ∈ rules, DD ∣ R.budget) {l : Array Int} (h : Inv Y l) {k : ℕ} {gg : Array Int} {c : Int}
    (hr : rounds rules act l k gg c (Array.replicate 14 0) = true) : 0 < Sg Y gg + DD * c :=
  rounds_sound hN ha hb h k gg c _ ⟨by simp, fun r => by simp [Array.getD], by simp [Array.getD]⟩ hr

lemma ite_false_eq {c : Prop} [Decidable c] {b : Bool} (h : (if c then false else b) = true) : b = true := by
  split_ifs at h; exact h

/-- **Lemma D2-affine**: the rule `affine14` never discards a box holding `Y`. -/
theorem affine14_sound {P : MProb} (H : HypA P Y) (hb : ∀ R ∈ P.rules, DD ∣ R.budget)
    (hθ : 0 ≤ P.idx * P.threshold) {l : Array Int} {act : Array (Option (List ℕ))} (h : Inv Y l)
    (ha : ActOK P.rules act Y) (hf : affine14 P.signs P.rules P.idx P.threshold l act = true) : Big Y P := by
  unfold affine14 at hf
  simp only at hf
  replace hf := ite_false_eq (ite_false_eq hf)
  have hpos := rounds_init H.rowN ha hb h hf
  have base := affine_base H.rowN H.sign h
  set n : ℤ := MM ^ 4 * P.idx * P.threshold with hn
  have hn0 : 0 ≤ n := by rw [hn, mul_assoc]; exact mul_nonneg (by norm_num [MM]) hθ
  have ht : n ≤ (n + 1599).tdiv 1600 * 1600 := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  set target := (n + 1599).tdiv 1600
  push_cast at hpos base
  have hDD : (0 : ℝ) < DD := by norm_num [DD]
  have hdZ : BoxSearch.det4 (Matrix.of fun i j : Fin 4 => Y i j / DD) = (1 / (DD : ℝ)) ^ 4 * Y.det := by
    have hm : (Matrix.of fun i j : Fin 4 => Y i j / DD) = (1 / (DD : ℝ)) • Y := by
      ext i j; simp [div_eq_inv_mul]
    rw [BoxSearch.det4_eq, hm, Matrix.det_smul, Fintype.card_fin]
  set dZ := BoxSearch.det4 (Matrix.of fun i j : Fin 4 => Y i j / DD)
  have hgt : (target : ℝ) < |dZ| := by
    by_contra hc
    have : (DD : ℝ) * |dZ| ≤ DD * target := mul_le_mul_of_nonneg_left (not_lt.mp hc) hDD.le
    linarith
  have ht' : (n : ℝ) ≤ target * 1600 := by exact_mod_cast ht
  unfold Big
  rw [hdZ, abs_mul, abs_of_pos (by positivity)] at hgt
  have hn' : (n : ℝ) = (MM : ℝ) ^ 4 * P.idx * P.threshold := by rw [hn]; push_cast; ring
  have hNN : (NN : ℝ) = MM * DD := by norm_num [NN, MM, DD]
  rw [hNN]
  have hD4 : (0 : ℝ) < (DD : ℝ) ^ 4 := by positivity
  have key : (DD : ℝ) ^ 4 * target < |Y.det| := by
    have : (1 / (DD : ℝ)) ^ 4 * |Y.det| * DD ^ 4 = |Y.det| := by field_simp
    nlinarith
  nlinarith

end MassBox

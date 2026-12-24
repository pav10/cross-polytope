import CrossPolytope.D1S15Data
import CrossPolytope.BoxSound
import CrossPolytope.D2S910

/-!
# Stratum 15 is excluded (paper v1n §5.5, Lemma D1-cases15 and Proposition D1 for `s = 15`)

The frame coordinates of the paper are `Y r = X (π r)`, `π = (2, 0, 1, 3)` (`π15`), with frame lattice
`Γ₁₅ = ℤ⁴ + ℤ(0, ⅓, ⅓, ⅓) + ℤ(½, 0, 0, ½)`.  The tests `T15` (the `6 c` of the 39 vectors of the paper, which
contain the 9 of cases (1±)) are checked in `stratumLat 15` through `π`.  Lemma D1-cases15 (`reduce15`) brings
`Y` to one of the five normal forms `NF15 k`, whose parameters `par15 k Y` (scaled by `S = 960`) solve the box
problem `p15 k`; the run fact `run15` (`lake exe boxrun15`) and `BoxSearch.run_sound` give `|det Y| > 243/50`.
-/

open Matrix BoxSearch BoxSearch.S15

namespace CrossPolytope

def π15 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2

/-- The tests: `6 c` for the 39 vectors `c` of the paper, in the coordinates `Y`. -/
def T15 : List (List ℤ) := [[0, 0, 6, -6], [0, 2, -4, 2], [0, 2, 2, -4], [0, 4, -2, -2], [0, 6, -6, 0], [0, 6, 0, -6], [3, -6, 0, -3], [3, -6, 0, 3], [3, -4, -4, -1], [3, -4, 2, -1], [3, -2, -2, -5], [3, -2, -2, 1], [3, -2, 4, 1], [3, 0, -6, -3], [3, 0, -6, 3], [3, 0, 0, -9], [3, 0, 0, -3], [3, 0, 0, 3], [3, 0, 0, 9], [3, 0, 6, -3], [3, 0, 6, 3], [3, 2, -4, -1], [3, 2, 2, -1], [3, 2, 2, 5], [3, 4, -2, 1], [3, 4, 4, 1], [3, 6, 0, -3], [3, 6, 0, 3], [6, -6, 0, 0], [6, -2, -2, -2], [6, 0, -6, 0], [6, 0, 0, -6], [6, 0, 0, 6], [6, 0, 6, 0], [6, 2, 2, 2], [6, 6, 0, 0], [9, 0, 0, -3], [9, 0, 0, 3], [12, 0, 0, 0]]

/-- The data: membership through `π`, the vectors of Lemma B-sign, closure under the two row moves, the tests of
the five problems among `T15`, the problems well formed. -/
theorem s15_data : stP 15 = 6 ∧
    (T15.all fun c => memOK 15 (rowTest π15 one4 (toV c)) && decide (toV c ≠ 0)) = true ∧
    memOK 15 ![2, 2, 0, 2] = true ∧ memOK 15 ![0, 0, 3, 3] = true ∧ memOK 15 ![0, 0, 3, -3] = true ∧
    closedRow T15 1 ![-1, 1, 1, 1] = true ∧ closedRow T15 (Equiv.swap 1 2) one4 = true ∧
    (∀ k : Fin 5, ((p15 k).C.all fun c => T15.any fun d => decide (c = toV d) || decide (c = -toV d)) = true) ∧
    (∀ k : Fin 5, wfB (p15 k) 8 = true ∧ (lo15 k).length = 8 ∧ (hi15 k).length = 8 ∧
      (p15 k).bnd = 11520 ∧ (p15 k).th = 960 ^ 4 * 243 / 50) := by
  decide +kernel

lemma pi15 : π15 0 = 2 ∧ π15 1 = 0 ∧ π15 2 = 1 ∧ π15 3 = 3 := by decide

/-- The frame facts in the coordinates `Y`. -/
theorem frame15 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (he : frameLat B X = stratumLat 15) :
    GoodT T15 6 (rowMove π15 one4 X) ∧ |(rowMove π15 one4 X).det| = |X.det| ∧
      (∀ k (i j : Fin 4), i ≠ 0 → j ≠ 0 → 0 ≤ rowMove π15 one4 X i k * rowMove π15 one4 X j k) ∧
      ∀ k, rowMove π15 one4 X 0 k * rowMove π15 one4 X 3 k = 0 := by
  obtain ⟨hp, hT, m1, m2, m3, -⟩ := s15_data
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hT
  have hg : ∀ r, |((one4 r : ℤ) : ℝ)| = 1 := fun r => by simp [one4]
  have hY : ∀ r k, rowMove π15 one4 X r k = X (π15 r) k := fun r k => by simp [rowMove, one4]
  obtain ⟨p0, p1, p2, p3⟩ := pi15
  refine ⟨⟨fun r => by simp only [hY]; exact (hX.2 (π15 r)).2, fun c hc => ?_⟩, rowMove_det _ hg _, ?_, ?_⟩
  · rw [tv_row]
    have := passes_of_frame hB hX he (hT c hc).1 (fun h0 => (hT c hc).2 ?_)
    · rwa [hp] at this
    · funext r
      have := congrFun h0 (π15 r)
      simpa [rowTest, one4] using this
  · intro k i j hi hj
    have hc : (stP 15 : ℝ)⁻¹ • toR ![2, 2, 0, 2] ∈ frameLat B X := by
      rw [he]; exact memOK_sound m1
    have hl : l1 ((stP 15 : ℝ)⁻¹ • toR ![2, 2, 0, 2]) = 1 := by
      rw [hp]; simp [l1, Fin.sum_univ_four, toR]; norm_num
    have ci : ∀ i : Fin 4, i ≠ 0 → ((stP 15 : ℝ)⁻¹ • toR ![2, 2, 0, 2]) (π15 i) = 1 / 3 := by
      intro i hi; rw [hp]
      obtain ⟨p0, p1, p2, p3⟩ := pi15
      fin_cases i <;> simp_all [toR] <;> norm_num
    have := B_sign hB hX hc hl (π15 i) (π15 j) k
    rw [ci i hi, ci j hj, show (1 / 3 * X (π15 i) k) * (1 / 3 * X (π15 j) k) =
      (1 / 9) * (X (π15 i) k * X (π15 j) k) by ring] at this
    rw [hY, hY]
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1 / 9) (not_le.mp hneg)
    linarith
  · intro k
    have hc := (show (stP 15 : ℝ)⁻¹ • toR ![0, 0, 3, 3] ∈ frameLat B X by
      rw [he]; exact memOK_sound m2)
    have hd := (show (stP 15 : ℝ)⁻¹ • toR ![0, 0, 3, -3] ∈ frameLat B X by
      rw [he]; exact memOK_sound m3)
    rw [hY, hY, p0, p3]
    refine B_disjoint hB hX hc ?_ hd ?_ (i := 2) (j := 3) ?_ ?_ k <;>
      simp [hp, l1, Fin.sum_univ_four, toR] <;> norm_num

/-! ## The normal forms of Lemma D1-cases15 -/

/-- Rows `2, 3` (`a`, `b`) nonnegative of mass `2`. -/
def Rows12 (Y : Mat) : Prop :=
  (∀ k, 0 ≤ Y 1 k ∧ 0 ≤ Y 2 k) ∧ Y 1 0 + Y 1 1 + Y 1 2 + Y 1 3 = 2 ∧ Y 2 0 + Y 2 1 + Y 2 2 + Y 2 3 = 2

/-- Case (1±) (`k = 0`: `t ≥ 0`; `k = 1`: `t ≤ 0`), case (2) (`k = 2`), case (3+) (`k = 3`), case (3−) (`k = 4`). -/
def NF15 (Y : Mat) : Fin 5 → Prop
  | 0 => Rows12 Y ∧ Y 0 0 = 2 - Y 0 1 ∧ 0 ≤ Y 0 1 ∧ Y 0 1 ≤ 1 ∧ Y 0 2 = 0 ∧ Y 0 3 = 0 ∧ Y 3 0 = 0 ∧ Y 3 1 = 0 ∧
      0 ≤ Y 3 2 ∧ Y 3 2 ≤ 1 ∧ Y 3 3 = 2 - Y 3 2 ∧ Y 1 0 + Y 1 1 ≤ Y 2 0 + Y 2 1
  | 1 => Rows12 Y ∧ Y 0 0 = 2 + Y 0 1 ∧ -1 ≤ Y 0 1 ∧ Y 0 1 ≤ 0 ∧ Y 0 2 = 0 ∧ Y 0 3 = 0 ∧ Y 3 0 = 0 ∧ Y 3 1 = 0 ∧
      0 ≤ Y 3 2 ∧ Y 3 2 ≤ 1 ∧ Y 3 3 = 2 - Y 3 2 ∧ Y 1 0 + Y 1 1 ≤ Y 2 0 + Y 2 1
  | 2 => Rows12 Y ∧ Y 0 0 = 2 ∧ Y 0 1 = 0 ∧ Y 0 2 = 0 ∧ Y 0 3 = 0 ∧ Y 3 0 = 0 ∧ 0 ≤ Y 3 3 ∧
      Y 3 1 + Y 3 2 + Y 3 3 = 2 ∧ Y 3 2 ≤ Y 3 1 ∧ Y 3 3 ≤ Y 3 2 ∧ Y 1 0 ≤ Y 2 0
  | 3 => Rows12 Y ∧ 0 ≤ Y 0 2 ∧ Y 0 0 + Y 0 1 + Y 0 2 = 2 ∧ Y 0 3 = 0 ∧ Y 0 1 ≤ Y 0 0 ∧ Y 0 2 ≤ Y 0 1 ∧
      Y 3 0 = 0 ∧ Y 3 1 = 0 ∧ Y 3 2 = 0 ∧ Y 3 3 = 2 ∧ Y 1 0 ≤ Y 2 0
  | 4 => Rows12 Y ∧ 0 ≤ Y 0 1 ∧ Y 0 2 ≤ 0 ∧ Y 0 0 + Y 0 1 - Y 0 2 = 2 ∧ Y 0 3 = 0 ∧ Y 0 1 ≤ Y 0 0 ∧
      Y 3 0 = 0 ∧ Y 3 1 = 0 ∧ Y 3 2 = 0 ∧ Y 3 3 = 2 ∧ Y 1 0 ≤ Y 2 0

/-- The parameters, scaled by `S = 960`. -/
noncomputable def par15 (Y : Mat) : Fin 5 → List ℝ
  | 0 | 1 => [960 * Y 0 1, 960 * Y 1 0, 960 * Y 1 1, 960 * Y 1 2, 960 * Y 2 0, 960 * Y 2 1, 960 * Y 2 2, 960 * Y 3 2]
  | 2 => [960 * Y 1 0, 960 * Y 1 1, 960 * Y 1 2, 960 * Y 2 0, 960 * Y 2 1, 960 * Y 2 2, 960 * Y 3 1, 960 * Y 3 2]
  | _ => [960 * Y 0 0, 960 * Y 0 1, 960 * Y 1 0, 960 * Y 1 1, 960 * Y 1 2, 960 * Y 2 0, 960 * Y 2 1, 960 * Y 2 2]

theorem realise15_0 {Y : Mat} (h : NF15 Y 0) :
    Xs (p15 0) (par15 Y 0) = (960 : ℝ) • Y ∧ boxR ((lo15 0).map Int.cast) ((hi15 0).map Int.cast) (par15 Y 0) ∧
      ∀ ab ∈ (p15 0).A, dotR ab.1 (par15 Y 0) ≤ ab.2 := by
  obtain ⟨⟨hn, ha, hb⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have := hn 0; have := hn 1; have := hn 2; have := hn 3
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Xs, XR, castE, dotRR, mkE15, p15, p15_core_1, E15_core_1, par15] <;> linarith
  · simp [boxR, lo15, hi15, lo15_core_1, hi15_core_1, par15]
    constructorm* _ ∧ _ <;> linarith
  · simp [p15, p15_core_1, A15_core_1, dotR, dotRR, par15]
    constructorm* _ ∧ _ <;> linarith

theorem realise15_1 {Y : Mat} (h : NF15 Y 1) :
    Xs (p15 1) (par15 Y 1) = (960 : ℝ) • Y ∧ boxR ((lo15 1).map Int.cast) ((hi15 1).map Int.cast) (par15 Y 1) ∧
      ∀ ab ∈ (p15 1).A, dotR ab.1 (par15 Y 1) ≤ ab.2 := by
  obtain ⟨⟨hn, ha, hb⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have := hn 0; have := hn 1; have := hn 2; have := hn 3
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Xs, XR, castE, dotRR, mkE15, p15, p15_core_m1, E15_core_m1, par15] <;> linarith
  · simp [boxR, lo15, hi15, lo15_core_m1, hi15_core_m1, par15]
    constructorm* _ ∧ _ <;> linarith
  · simp [p15, p15_core_m1, A15_core_m1, dotR, dotRR, par15]
    constructorm* _ ∧ _ <;> linarith

theorem realise15_2 {Y : Mat} (h : NF15 Y 2) :
    Xs (p15 2) (par15 Y 2) = (960 : ℝ) • Y ∧ boxR ((lo15 2).map Int.cast) ((hi15 2).map Int.cast) (par15 Y 2) ∧
      ∀ ab ∈ (p15 2).A, dotR ab.1 (par15 Y 2) ≤ ab.2 := by
  obtain ⟨⟨hn, ha, hb⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have := hn 0; have := hn 1; have := hn 2; have := hn 3
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Xs, XR, castE, dotRR, mkE15, p15, p15_x1_0, E15_x1_0, par15] <;> linarith
  · simp [boxR, lo15, hi15, lo15_x1_0, hi15_x1_0, par15]
    constructorm* _ ∧ _ <;> linarith
  · simp [p15, p15_x1_0, A15_x1_0, dotR, dotRR, par15]
    constructorm* _ ∧ _ <;> linarith

theorem realise15_3 {Y : Mat} (h : NF15 Y 3) :
    Xs (p15 3) (par15 Y 3) = (960 : ℝ) • Y ∧ boxR ((lo15 3).map Int.cast) ((hi15 3).map Int.cast) (par15 Y 3) ∧
      ∀ ab ∈ (p15 3).A, dotR ab.1 (par15 Y 3) ≤ ab.2 := by
  obtain ⟨⟨hn, ha, hb⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have := hn 0; have := hn 1; have := hn 2; have := hn 3
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Xs, XR, castE, dotRR, mkE15, p15, p15_x4_0, E15_x4_0, par15] <;> linarith
  · simp [boxR, lo15, hi15, lo15_x4_0, hi15_x4_0, par15]
    constructorm* _ ∧ _ <;> linarith
  · simp [p15, p15_x4_0, A15_x4_0, dotR, dotRR, par15]
    constructorm* _ ∧ _ <;> linarith

theorem realise15_4 {Y : Mat} (h : NF15 Y 4) :
    Xs (p15 4) (par15 Y 4) = (960 : ℝ) • Y ∧ boxR ((lo15 4).map Int.cast) ((hi15 4).map Int.cast) (par15 Y 4) ∧
      ∀ ab ∈ (p15 4).A, dotR ab.1 (par15 Y 4) ≤ ab.2 := by
  obtain ⟨⟨hn, ha, hb⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have := hn 0; have := hn 1; have := hn 2; have := hn 3
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Xs, XR, castE, dotRR, mkE15, p15, p15_x4_1, E15_x4_1, par15] <;> linarith
  · simp [boxR, lo15, hi15, lo15_x4_1, hi15_x4_1, par15]
    constructorm* _ ∧ _ <;> linarith
  · simp [p15, p15_x4_1, A15_x4_1, dotR, dotRR, par15]
    constructorm* _ ∧ _ <;> linarith

theorem realise15 {Y : Mat} {k : Fin 5} (h : NF15 Y k) :
    Xs (p15 k) (par15 Y k) = (960 : ℝ) • Y ∧ boxR ((lo15 k).map Int.cast) ((hi15 k).map Int.cast) (par15 Y k) ∧
      ∀ ab ∈ (p15 k).A, dotR ab.1 (par15 Y k) ≤ ab.2 := by
  fin_cases k
  exacts [realise15_0 h, realise15_1 h, realise15_2 h, realise15_3 h, realise15_4 h]

/-! ## Lemma D1-cases15: the moves -/

/-- The invariant of the reduction. -/
def Inv15 (Y : Mat) : Prop :=
  GoodT T15 6 Y ∧ (∀ k, 0 ≤ Y 1 k ∧ 0 ≤ Y 2 k ∧ 0 ≤ Y 3 k) ∧ ∀ k, Y 0 k * Y 3 k = 0

noncomputable def cp (σ : Equiv.Perm (Fin 4)) (Y : Mat) : Mat := colMove σ (fun _ => 1) Y
noncomputable def ng (Y : Mat) : Mat := rowMove 1 ![-1, 1, 1, 1] Y
noncomputable def sw (Y : Mat) : Mat := rowMove (Equiv.swap 1 2) one4 Y

@[simp] lemma cp_apply (σ : Equiv.Perm (Fin 4)) (Y : Mat) (r k : Fin 4) : cp σ Y r k = Y r (σ k) := by
  simp [cp, colMove]
@[simp] lemma ng_0 (Y : Mat) (k : Fin 4) : ng Y 0 k = -Y 0 k := by simp [ng, rowMove]
@[simp] lemma ng_1 (Y : Mat) (k : Fin 4) : ng Y 1 k = Y 1 k := by simp [ng, rowMove]
@[simp] lemma ng_2 (Y : Mat) (k : Fin 4) : ng Y 2 k = Y 2 k := by simp [ng, rowMove]
@[simp] lemma ng_3 (Y : Mat) (k : Fin 4) : ng Y 3 k = Y 3 k := by simp [ng, rowMove]
@[simp] lemma sw_0 (Y : Mat) (k : Fin 4) : sw Y 0 k = Y 0 k := by
  simp [sw, rowMove, one4, Equiv.swap_apply_of_ne_of_ne]
@[simp] lemma sw_1 (Y : Mat) (k : Fin 4) : sw Y 1 k = Y 2 k := by simp [sw, rowMove, one4]
@[simp] lemma sw_2 (Y : Mat) (k : Fin 4) : sw Y 2 k = Y 1 k := by simp [sw, rowMove, one4]
@[simp] lemma sw_3 (Y : Mat) (k : Fin 4) : sw Y 3 k = Y 3 k := by
  simp [sw, rowMove, one4, Equiv.swap_apply_of_ne_of_ne]

lemma inv_cp {Y : Mat} (h : Inv15 Y) (σ : Equiv.Perm (Fin 4)) : Inv15 (cp σ Y) ∧ |(cp σ Y).det| = |Y.det| := by
  have he1 : ∀ k : Fin 4, |(fun _ => (1 : ℝ)) k| = 1 := fun k => by simp
  refine ⟨⟨colMove_good h.1 σ he1, fun k => ?_, fun k => ?_⟩, colMove_det σ he1 Y⟩
  · simp only [cp_apply]; exact h.2.1 (σ k)
  · simp only [cp_apply]; exact h.2.2 (σ k)

lemma inv_ng {Y : Mat} (h : Inv15 Y) : Inv15 (ng Y) ∧ |(ng Y).det| = |Y.det| := by
  obtain ⟨-, -, -, -, -, hc, -, -, -⟩ := s15_data
  have hg : ∀ r, |((((![-1, 1, 1, 1] : Fin 4 → ℤ) r) : ℤ) : ℝ)| = 1 := fun r => by fin_cases r <;> simp
  refine ⟨⟨rowMove_good h.1 hg hc, fun k => ?_, fun k => ?_⟩, rowMove_det _ hg Y⟩
  · simp only [ng_1, ng_2, ng_3]; exact h.2.1 k
  · simp only [ng_0, ng_3, neg_mul, h.2.2 k, neg_zero]

lemma inv_sw {Y : Mat} (h : Inv15 Y) : Inv15 (sw Y) ∧ |(sw Y).det| = |Y.det| := by
  obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := s15_data
  have hg : ∀ r, |((one4 r : ℤ) : ℝ)| = 1 := fun r => by simp [one4]
  refine ⟨⟨rowMove_good h.1 hg hc, fun k => ?_, fun k => ?_⟩, rowMove_det _ hg Y⟩
  · simp only [sw_1, sw_2, sw_3]; exact ⟨(h.2.1 k).2.1, (h.2.1 k).1, (h.2.1 k).2.2⟩
  · simp only [sw_0, sw_3]; exact h.2.2 k

/-- Interchange `X₂, X₃` so that `f X₂ ≤ f X₃`. -/
lemma ab_fix {Y : Mat} (h : Inv15 Y) (f : (Fin 4 → ℝ) → ℝ) : ∃ Y' : Mat, Inv15 Y' ∧ |Y'.det| = |Y.det| ∧
    Y' 0 = Y 0 ∧ Y' 3 = Y 3 ∧ f (Y' 1) ≤ f (Y' 2) := by
  by_cases hf : f (Y 1) ≤ f (Y 2)
  · exact ⟨Y, h, rfl, rfl, rfl, hf⟩
  · refine ⟨sw Y, (inv_sw h).1, (inv_sw h).2, funext (sw_0 Y), funext (sw_3 Y), ?_⟩
    rw [show sw Y 1 = Y 2 from funext (sw_1 Y), show sw Y 2 = Y 1 from funext (sw_2 Y)]; linarith

lemma rows12 {Y : Mat} (h : Inv15 Y) : Rows12 Y := by
  refine ⟨fun k => ⟨(h.2.1 k).1, (h.2.1 k).2.1⟩, ?_, ?_⟩
  · have := h.1.1 1; rw [Fin.sum_univ_four] at this
    rw [abs_of_nonneg (h.2.1 0).1, abs_of_nonneg (h.2.1 1).1, abs_of_nonneg (h.2.1 2).1,
      abs_of_nonneg (h.2.1 3).1] at this; exact this
  · have := h.1.1 2; rw [Fin.sum_univ_four] at this
    rw [abs_of_nonneg (h.2.1 0).2.1, abs_of_nonneg (h.2.1 1).2.1, abs_of_nonneg (h.2.1 2).2.1,
      abs_of_nonneg (h.2.1 3).2.1] at this; exact this

/-! ## Combinatorial lemmas (decided) -/

theorem sort_c2 : ∀ u : Fin 4 → Bool, cnt u = 2 → ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4, u (σ j) = decide (2 ≤ j.val) := by
  decide
theorem sort_c3 : ∀ u : Fin 4 → Bool, cnt u = 3 → ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4, u (σ j) = decide (1 ≤ j.val) := by
  decide
theorem sort_c1 : ∀ u : Fin 4 → Bool, cnt u = 1 → ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4, u (σ j) = decide (j.val = 3) := by
  decide
theorem sort_n1 : ∀ u : Fin 4 → Bool, u 3 = false → cnt u = 1 →
    ∃ σ : Equiv.Perm (Fin 4), σ 3 = 3 ∧ ∀ j : Fin 4, u (σ j) = decide (j.val = 2) := by
  decide
theorem cnt_flip3 : ∀ u v : Fin 4 → Bool, u 3 = false → v 3 = false → (∀ k, v k = true → u k = false) → 2 ≤ cnt u → cnt v ≤ 1 := by
  decide
theorem cnt_le3 : ∀ u : Fin 4 → Bool, (∃ k, u k = false) → cnt u ≤ 3 := by decide

lemma sortA_of {w : Fin 4 → ℝ} (σ : Equiv.Perm (Fin 4)) {a b c : Fin 4}
    (h : σ 0 = 0 ∧ σ 1 = a ∧ σ 2 = b ∧ σ 3 = c) (h1 : w b ≤ w a) (h2 : w c ≤ w b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ w (σ 2) ≤ w (σ 1) ∧ w (σ 3) ≤ w (σ 2) :=
  ⟨σ, h.1, by rw [h.2.1, h.2.2.1]; exact h1, by rw [h.2.2.1, h.2.2.2]; exact h2⟩

/-- Sort the last three entries of `w` in decreasing order. -/
lemma sortA (w : Fin 4 → ℝ) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ w (σ 2) ≤ w (σ 1) ∧ w (σ 3) ≤ w (σ 2) := by
  rcases le_total (w 2) (w 1) with h12 | h12 <;> rcases le_total (w 3) (w 2) with h23 | h23 <;>
    rcases le_total (w 3) (w 1) with h13 | h13
  · exact sortA_of 1 (a := 1) (b := 2) (c := 3) (by decide) h12 h23
  · exact sortA_of 1 (a := 1) (b := 2) (c := 3) (by decide) h12 h23
  · exact sortA_of (Equiv.swap 2 3) (a := 1) (b := 3) (c := 2) (by decide) h13 h23
  · exact sortA_of (Equiv.swap 2 3 * Equiv.swap 1 2) (a := 3) (b := 1) (c := 2) (by decide) h13 h12
  · exact sortA_of (Equiv.swap 1 2) (a := 2) (b := 1) (c := 3) (by decide) h12 h13
  · exact sortA_of (Equiv.swap 1 2 * Equiv.swap 2 3) (a := 2) (b := 3) (c := 1) (by decide) h23 h13
  · exact sortA_of (Equiv.swap 1 3) (a := 3) (b := 2) (c := 1) (by decide) h23 h12
  · exact sortA_of (Equiv.swap 1 3) (a := 3) (b := 2) (c := 1) (by decide) h23 h12

lemma sortB_of {w : Fin 4 → ℝ} (σ : Equiv.Perm (Fin 4)) {a b c : Fin 4}
    (h : σ 3 = 3 ∧ σ 0 = a ∧ σ 1 = b ∧ σ 2 = c) (h1 : w b ≤ w a) (h2 : w c ≤ w b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 3 = 3 ∧ w (σ 1) ≤ w (σ 0) ∧ w (σ 2) ≤ w (σ 1) :=
  ⟨σ, h.1, by rw [h.2.1, h.2.2.1]; exact h1, by rw [h.2.2.1, h.2.2.2]; exact h2⟩

/-- Sort the first three entries of `w` in decreasing order. -/
lemma sortB (w : Fin 4 → ℝ) : ∃ σ : Equiv.Perm (Fin 4), σ 3 = 3 ∧ w (σ 1) ≤ w (σ 0) ∧ w (σ 2) ≤ w (σ 1) := by
  rcases le_total (w 1) (w 0) with h01 | h01 <;> rcases le_total (w 2) (w 1) with h12 | h12 <;>
    rcases le_total (w 2) (w 0) with h02 | h02
  · exact sortB_of 1 (a := 0) (b := 1) (c := 2) (by decide) h01 h12
  · exact sortB_of 1 (a := 0) (b := 1) (c := 2) (by decide) h01 h12
  · exact sortB_of (Equiv.swap 1 2) (a := 0) (b := 2) (c := 1) (by decide) h02 h12
  · exact sortB_of (Equiv.swap 1 2 * Equiv.swap 0 1) (a := 2) (b := 0) (c := 1) (by decide) h02 h01
  · exact sortB_of (Equiv.swap 0 1) (a := 1) (b := 0) (c := 2) (by decide) h01 h02
  · exact sortB_of (Equiv.swap 0 1 * Equiv.swap 1 2) (a := 1) (b := 2) (c := 0) (by decide) h12 h02
  · exact sortB_of (Equiv.swap 0 2) (a := 2) (b := 1) (c := 0) (by decide) h12 h01
  · exact sortB_of (Equiv.swap 0 2) (a := 2) (b := 1) (c := 0) (by decide) h12 h01

/-! ## Lemma D1-cases15: the cases -/

lemma norm4 {Y : Mat} (h : GoodT T15 6 Y) (r : Fin 4) : |Y r 0| + |Y r 1| + |Y r 2| + |Y r 3| = 2 := by
  have := h.1 r; rwa [Fin.sum_univ_four] at this

/-- Column signs make `X₂, X₃, X₄ ≥ 0` (Lemma B-sign for `(0, ⅓, ⅓, ⅓)`). -/
lemma to_inv {Y : Mat} (hG : GoodT T15 6 Y) (hs : ∀ k (i j : Fin 4), i ≠ 0 → j ≠ 0 → 0 ≤ Y i k * Y j k)
    (hd : ∀ k, Y 0 k * Y 3 k = 0) : ∃ Y' : Mat, Inv15 Y' ∧ |Y'.det| = |Y.det| := by
  set e : Fin 4 → ℝ := fun k => if Y 1 k < 0 ∨ Y 2 k < 0 ∨ Y 3 k < 0 then -1 else 1
  have he : ∀ k, |e k| = 1 := fun k => by simp only [e]; split_ifs <;> simp
  have hee : ∀ k, e k * e k = 1 := fun k => by simp only [e]; split_ifs <;> norm_num
  refine ⟨colMove 1 e Y, ⟨colMove_good hG 1 he, fun k => ?_, fun k => ?_⟩, colMove_det 1 he Y⟩
  · simp only [colMove, Equiv.Perm.coe_one, id, e]
    have h12 := hs k 1 2 (by decide) (by decide); have h13 := hs k 1 3 (by decide) (by decide)
    have h23 := hs k 2 3 (by decide) (by decide)
    split_ifs with hn
    · rcases hn with hn | hn | hn <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · push_neg at hn; exact ⟨by linarith [hn.1], by linarith [hn.2.1], by linarith [hn.2.2]⟩
  · simp only [colMove, Equiv.Perm.coe_one, id]
    linear_combination e k * e k * hd k

/-- `|S| = 2`: cases (1±). -/
lemma case_c2 {Y : Mat} (h : Inv15 Y) (hc : cnt (fun k => decide (Y 3 k ≠ 0)) = 2) :
    ∃ Y' : Mat, ∃ k : Fin 5, NF15 Y' k ∧ GoodT T15 6 Y' ∧ |Y'.det| = |Y.det| := by
  obtain ⟨σ, hσ⟩ := sort_c2 _ hc
  obtain ⟨h1, d1⟩ := inv_cp h σ
  set Y1 := cp σ Y
  have A1 : Y1 3 0 = 0 ∧ Y1 3 1 = 0 ∧ Y1 0 2 = 0 ∧ Y1 0 3 = 0 := by
    have z : ∀ j : Fin 4, j.val < 2 → Y1 3 j = 0 := fun j hj => by
      have := hσ j; rw [decide_eq_false (Nat.not_le.mpr hj)] at this
      simpa [Y1] using this
    have nz : ∀ j : Fin 4, 2 ≤ j.val → Y1 0 j = 0 := fun j hj => by
      have := hσ j; rw [decide_eq_true hj] at this
      have h3 : Y 3 (σ j) ≠ 0 := by simpa using this
      simpa [Y1] using (mul_eq_zero.1 (h.2.2 (σ j))).resolve_right h3
    exact ⟨z 0 (by decide), z 1 (by decide), nz 2 (by decide), nz 3 (by decide)⟩
  -- |x₂| ≤ |x₁|
  obtain ⟨Y2, h2, d2, A2, B2⟩ : ∃ Y2 : Mat, Inv15 Y2 ∧ |Y2.det| = |Y.det| ∧
      (Y2 3 0 = 0 ∧ Y2 3 1 = 0 ∧ Y2 0 2 = 0 ∧ Y2 0 3 = 0) ∧ |Y2 0 1| ≤ |Y2 0 0| := by
    by_cases hx : |Y1 0 1| ≤ |Y1 0 0|
    · exact ⟨Y1, h1, d1, A1, hx⟩
    · refine ⟨cp (Equiv.swap 0 1) Y1, (inv_cp h1 _).1, by rw [(inv_cp h1 _).2, d1], ?_, ?_⟩
      · simp only [cp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        exact ⟨A1.2.1, A1.1, A1.2.2.1, A1.2.2.2⟩
      · simp only [cp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; linarith
  -- x₁ ≥ 0
  obtain ⟨Y3, h3, d3, A3, B3, C3⟩ : ∃ Y3 : Mat, Inv15 Y3 ∧ |Y3.det| = |Y.det| ∧
      (Y3 3 0 = 0 ∧ Y3 3 1 = 0 ∧ Y3 0 2 = 0 ∧ Y3 0 3 = 0) ∧ |Y3 0 1| ≤ |Y3 0 0| ∧ 0 ≤ Y3 0 0 := by
    by_cases hx : 0 ≤ Y2 0 0
    · exact ⟨Y2, h2, d2, A2, B2, hx⟩
    · refine ⟨ng Y2, (inv_ng h2).1, by rw [(inv_ng h2).2, d2], ?_, ?_, ?_⟩
      · simp only [ng_0, ng_3, A2, neg_zero, and_self]
      · simp only [ng_0, abs_neg]; exact B2
      · simp only [ng_0]; linarith
  -- q ≤ 2 - q
  obtain ⟨Y4, h4, d4, A4, B4, C4, D4⟩ : ∃ Y4 : Mat, Inv15 Y4 ∧ |Y4.det| = |Y.det| ∧
      (Y4 3 0 = 0 ∧ Y4 3 1 = 0 ∧ Y4 0 2 = 0 ∧ Y4 0 3 = 0) ∧ |Y4 0 1| ≤ |Y4 0 0| ∧ 0 ≤ Y4 0 0 ∧
      Y4 3 2 ≤ Y4 3 3 := by
    by_cases hq : Y3 3 2 ≤ Y3 3 3
    · exact ⟨Y3, h3, d3, A3, B3, C3, hq⟩
    · refine ⟨cp (Equiv.swap 2 3) Y3, (inv_cp h3 _).1, by rw [(inv_cp h3 _).2, d3], ?_, ?_, ?_, ?_⟩ <;>
        simp (disch := decide) only [cp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne]
      · exact ⟨A3.1, A3.2.1, A3.2.2.2, A3.2.2.1⟩
      · exact B3
      · exact C3
      · linarith
  -- a₁ + a₂ ≤ b₁ + b₂
  obtain ⟨Y5, h5, d5, e0, e3, E5⟩ := ab_fix h4 (fun r => r 0 + r 1)
  have r0 : ∀ k, Y5 0 k = Y4 0 k := fun k => congrFun e0 k
  have r3 : ∀ k, Y5 3 k = Y4 3 k := fun k => congrFun e3 k
  have n0 := norm4 h5.1 0; have n3 := norm4 h5.1 3
  rw [r0, r0, r0, r0, A4.2.2.1, A4.2.2.2, abs_zero, abs_of_nonneg C4] at n0
  rw [r3, r3, r3, r3, A4.1, A4.2.1, abs_zero, abs_of_nonneg (h4.2.1 2).2.2,
    abs_of_nonneg (h4.2.1 3).2.2] at n3
  have q0 := (h4.2.1 2).2.2
  rcases le_total 0 (Y4 0 1) with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg C4] at B4; rw [abs_of_nonneg ht] at n0
    refine ⟨Y5, 0, ⟨rows12 h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, E5⟩, h5.1, d5.trans d4⟩ <;>
      simp only [r0, r3, A4.1, A4.2.1, A4.2.2.1, A4.2.2.2] <;> linarith
  · rw [abs_of_nonpos ht, abs_of_nonneg C4] at B4; rw [abs_of_nonpos ht] at n0
    refine ⟨Y5, 1, ⟨rows12 h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, E5⟩, h5.1, d5.trans d4⟩ <;>
      simp only [r0, r3, A4.1, A4.2.1, A4.2.2.1, A4.2.2.2] <;> linarith

lemma cp_fix {Y : Mat} {τ : Equiv.Perm (Fin 4)} {m r : Fin 4} (hτ : τ m = m) (hZ : ∀ k, k ≠ m → Y r k = 0) :
    (∀ k, k ≠ m → cp τ Y r k = 0) ∧ cp τ Y r m = Y r m := by
  refine ⟨fun k hk => ?_, by simp [hτ]⟩
  simp only [cp_apply]
  exact hZ _ fun h => hk (τ.injective (h.trans hτ.symm))

/-- `|S| = 3`: case (2). -/
lemma case_c3 {Y : Mat} (h : Inv15 Y) (hc : cnt (fun k => decide (Y 3 k ≠ 0)) = 3) :
    ∃ Y' : Mat, ∃ k : Fin 5, NF15 Y' k ∧ GoodT T15 6 Y' ∧ |Y'.det| = |Y.det| := by
  obtain ⟨σ, hσ⟩ := sort_c3 _ hc
  obtain ⟨h1, d1⟩ := inv_cp h σ
  set Y1 := cp σ Y
  have A1 : Y1 3 0 = 0 ∧ ∀ k, k ≠ 0 → Y1 0 k = 0 := by
    refine ⟨?_, fun j hj => ?_⟩
    · have hi := decide_eq_decide.1 (hσ 0)
      have : ¬ Y 3 (σ 0) ≠ 0 := fun h' => absurd (hi.1 h') (by decide)
      simpa [Y1] using this
    · have hi := decide_eq_decide.1 (hσ j)
      have h3 : Y 3 (σ j) ≠ 0 := hi.2 (Nat.one_le_iff_ne_zero.mpr fun h' => hj (Fin.ext h'))
      simpa [Y1] using (mul_eq_zero.1 (h.2.2 (σ j))).resolve_right h3
  have n1 := norm4 h1.1 0
  rw [A1.2 1 (by decide), A1.2 2 (by decide), A1.2 3 (by decide), abs_zero] at n1
  -- x₁ = 2
  obtain ⟨Y2, h2, d2, A2, B2⟩ : ∃ Y2 : Mat, Inv15 Y2 ∧ |Y2.det| = |Y.det| ∧
      (Y2 3 0 = 0 ∧ ∀ k, k ≠ 0 → Y2 0 k = 0) ∧ Y2 0 0 = 2 := by
    by_cases hx : 0 ≤ Y1 0 0
    · exact ⟨Y1, h1, d1, A1, by rw [abs_of_nonneg hx] at n1; linarith⟩
    · refine ⟨ng Y1, (inv_ng h1).1, by rw [(inv_ng h1).2, d1], ⟨by simp [A1.1], fun k hk => by simp [A1.2 k hk]⟩, ?_⟩
      simp only [ng_0]; rw [abs_of_neg (not_le.mp hx)] at n1; linarith
  -- sort the last three entries of X₄
  obtain ⟨τ, hτ0, s1, s2⟩ := sortA (fun j => Y2 3 j)
  obtain ⟨h3, d3⟩ := inv_cp h2 τ
  have Z0 := cp_fix (Y := Y2) hτ0 A2.2
  have z30 : cp τ Y2 3 0 = 0 := by simp [hτ0, A2.1]
  obtain ⟨Y4, h4, d4, e0, e3, E4⟩ := ab_fix h3 (fun r => r 0)
  have r0 : ∀ k, Y4 0 k = cp τ Y2 0 k := fun k => congrFun e0 k
  have r3 : ∀ k, Y4 3 k = cp τ Y2 3 k := fun k => congrFun e3 k
  have n3 := norm4 h4.1 3
  rw [abs_of_nonneg (h4.2.1 0).2.2, abs_of_nonneg (h4.2.1 1).2.2, abs_of_nonneg (h4.2.1 2).2.2,
    abs_of_nonneg (h4.2.1 3).2.2] at n3
  refine ⟨Y4, 2, ⟨rows12 h4, ?_, ?_, ?_, ?_, ?_, (h4.2.1 3).2.2, ?_, ?_, ?_, E4⟩, h4.1, d4.trans (d3.trans d2)⟩
  · rw [r0, Z0.2, B2]
  · rw [r0]; exact Z0.1 1 (by decide)
  · rw [r0]; exact Z0.1 2 (by decide)
  · rw [r0]; exact Z0.1 3 (by decide)
  · rw [r3]; exact z30
  · rw [r3 0, z30] at n3; linarith
  · rw [r3, r3]; simpa using s1
  · rw [r3, r3]; simpa using s2

lemma cp01 (Z : Mat) (r : Fin 4) : cp (Equiv.swap 0 1) Z r 0 = Z r 1 ∧ cp (Equiv.swap 0 1) Z r 1 = Z r 0 ∧
    cp (Equiv.swap 0 1) Z r 2 = Z r 2 ∧ cp (Equiv.swap 0 1) Z r 3 = Z r 3 := by
  simp (disch := decide) [cp_apply, Equiv.swap_apply_of_ne_of_ne]

/-- `|S| = 1`: cases (3±). -/
lemma case_c1 {Y : Mat} (h : Inv15 Y) (hc : cnt (fun k => decide (Y 3 k ≠ 0)) = 1) :
    ∃ Y' : Mat, ∃ k : Fin 5, NF15 Y' k ∧ GoodT T15 6 Y' ∧ |Y'.det| = |Y.det| := by
  obtain ⟨σ, hσ⟩ := sort_c1 _ hc
  obtain ⟨h1, d1⟩ := inv_cp h σ
  set Y1 := cp σ Y
  have A1 : (∀ k, k ≠ 3 → Y1 3 k = 0) ∧ Y1 0 3 = 0 := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have hi := decide_eq_decide.1 (hσ j)
      have : ¬ Y 3 (σ j) ≠ 0 := fun h' => hj (Fin.ext (hi.1 h'))
      simpa [Y1] using this
    · have hi := decide_eq_decide.1 (hσ 3)
      have h3 : Y 3 (σ 3) ≠ 0 := hi.2 rfl
      simpa [Y1] using (mul_eq_zero.1 (h.2.2 (σ 3))).resolve_right h3
  have B1 : Y1 3 3 = 2 := by
    have n3 := norm4 h1.1 3
    rw [A1.1 0 (by decide), A1.1 1 (by decide), A1.1 2 (by decide), abs_zero,
      abs_of_nonneg (h1.2.1 3).2.2] at n3; linarith
  -- at most one negative entry in X₁
  obtain ⟨Y2, h2, d2, A2, B2, C2⟩ : ∃ Y2 : Mat, Inv15 Y2 ∧ |Y2.det| = |Y.det| ∧
      ((∀ k, k ≠ 3 → Y2 3 k = 0) ∧ Y2 0 3 = 0) ∧ Y2 3 3 = 2 ∧ cnt (fun k => decide (Y2 0 k < 0)) ≤ 1 := by
    have w3 : (fun k => decide (Y1 0 k < 0)) 3 = false := by simp [A1.2]
    by_cases hn : 2 ≤ cnt (fun k => decide (Y1 0 k < 0))
    · refine ⟨ng Y1, (inv_ng h1).1, by rw [(inv_ng h1).2, d1], ⟨fun k hk => by simp [A1.1 k hk], by simp [A1.2]⟩,
        by simp [B1], cnt_flip3 _ _ w3 (by simp [A1.2]) (fun k hk => ?_) hn⟩
      simp only [ng_0, decide_eq_true_eq, Left.neg_neg_iff] at hk
      simpa using hk.le
    · exact ⟨Y1, h1, d1, A1, B1, by omega⟩
  have n0 := norm4 h2.1 0
  rw [A2.2, abs_zero, add_zero] at n0
  by_cases hz : cnt (fun k => decide (Y2 0 k < 0)) = 1
  · -- one negative entry: move it to the third column
    obtain ⟨τ, hτ3, hτ⟩ := sort_n1 _ (by simp [A2.2]) hz
    obtain ⟨h3, d3⟩ := inv_cp h2 τ
    have Z3 := cp_fix (Y := Y2) hτ3 A2.1
    have neg : ∀ j : Fin 4, (cp τ Y2 0 j < 0 ↔ j = 2) := fun j => by
      have hi := decide_eq_decide.1 (hτ j); simp only [cp_apply]
      exact ⟨fun hj => Fin.ext (hi.1 hj), fun hj => hi.2 (by rw [hj]; rfl)⟩
    have p0 : 0 ≤ cp τ Y2 0 0 := not_lt.mp fun h' => absurd ((neg 0).1 h') (by decide)
    have p1 : 0 ≤ cp τ Y2 0 1 := not_lt.mp fun h' => absurd ((neg 1).1 h') (by decide)
    have q2 : cp τ Y2 0 2 < 0 := (neg 2).2 rfl
    have z03 : cp τ Y2 0 3 = 0 := by simp [hτ3, A2.2]
    -- |x₂| ≤ |x₁|
    obtain ⟨Y4, h4, d4, A4, B4⟩ : ∃ Y4 : Mat, Inv15 Y4 ∧ |Y4.det| = |Y.det| ∧
        ((∀ k, k ≠ 3 → Y4 3 k = 0) ∧ Y4 3 3 = 2 ∧ Y4 0 3 = 0 ∧ 0 ≤ Y4 0 0 ∧ 0 ≤ Y4 0 1 ∧ Y4 0 2 < 0) ∧
        Y4 0 1 ≤ Y4 0 0 := by
      by_cases hx : cp τ Y2 0 1 ≤ cp τ Y2 0 0
      · exact ⟨cp τ Y2, h3, d3.trans d2, ⟨Z3.1, by rw [Z3.2, B2], z03, p0, p1, q2⟩, hx⟩
      · have Z' := cp_fix (Y := cp τ Y2) (τ := Equiv.swap 0 1) (m := 3)
          (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)) Z3.1
        obtain ⟨a0, a1, a2, a3⟩ := cp01 (cp τ Y2) 0
        refine ⟨cp (Equiv.swap 0 1) (cp τ Y2), (inv_cp h3 _).1, by rw [(inv_cp h3 _).2, d3, d2],
          ⟨Z'.1, by rw [Z'.2, Z3.2, B2], by rw [a3]; exact z03, by rw [a0]; exact p1, by rw [a1]; exact p0,
            by rw [a2]; exact q2⟩, by rw [a0, a1]; linarith⟩
    obtain ⟨Y5, h5, d5, e0, e3, E5⟩ := ab_fix h4 (fun r => r 0)
    have r0 : ∀ k, Y5 0 k = Y4 0 k := fun k => congrFun e0 k
    have r3 : ∀ k, Y5 3 k = Y4 3 k := fun k => congrFun e3 k
    have m0 := norm4 h4.1 0
    rw [abs_of_nonneg A4.2.2.2.1, abs_of_nonneg A4.2.2.2.2.1, abs_of_neg A4.2.2.2.2.2, A4.2.2.1, abs_zero] at m0
    refine ⟨Y5, 4, ⟨rows12 h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, E5⟩, h5.1, d5.trans d4⟩ <;>
      simp only [r0, r3]
    · exact A4.2.2.2.2.1
    · exact A4.2.2.2.2.2.le
    · linarith
    · exact A4.2.2.1
    · exact B4
    · exact A4.1 0 (by decide)
    · exact A4.1 1 (by decide)
    · exact A4.1 2 (by decide)
    · exact A4.2.1
  · -- no negative entry: sort
    have hz0 : cnt (fun k => decide (Y2 0 k < 0)) = 0 := by omega
    have nn : ∀ k, 0 ≤ Y2 0 k := fun k => by
      by_contra hk
      have hk' : (fun k => decide (Y2 0 k < 0)) k = true := by simpa using hk
      have := cnt_pos (fun k => decide (Y2 0 k < 0)) ⟨k, hk'⟩; omega
    obtain ⟨τ, hτ3, s1, s2⟩ := sortB (fun j => Y2 0 j)
    obtain ⟨h3, d3⟩ := inv_cp h2 τ
    have Z3 := cp_fix (Y := Y2) hτ3 A2.1
    obtain ⟨Y5, h5, d5, e0, e3, E5⟩ := ab_fix h3 (fun r => r 0)
    have r0 : ∀ k, Y5 0 k = cp τ Y2 0 k := fun k => congrFun e0 k
    have r3 : ∀ k, Y5 3 k = cp τ Y2 3 k := fun k => congrFun e3 k
    have m0 := norm4 h3.1 0
    have z03 : cp τ Y2 0 3 = 0 := by simp [hτ3, A2.2]
    have p : ∀ k, 0 ≤ cp τ Y2 0 k := fun k => by simp only [cp_apply]; exact nn _
    rw [abs_of_nonneg (p 0), abs_of_nonneg (p 1), abs_of_nonneg (p 2), z03, abs_zero, add_zero] at m0
    refine ⟨Y5, 3, ⟨rows12 h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, E5⟩, h5.1, d5.trans (d3.trans d2)⟩ <;>
      simp only [r0, r3]
    · exact p 2
    · exact m0
    · exact z03
    · simpa using s1
    · simpa using s2
    · exact Z3.1 0 (by decide)
    · exact Z3.1 1 (by decide)
    · exact Z3.1 2 (by decide)
    · rw [Z3.2, B2]

/-- **Lemma D1-cases15** [Lean]: a frame with the frame facts of stratum 15 has, after moves that keep the
tests and `|det|`, one of the five normal forms. -/
theorem reduce15 {Y : Mat} (hG : GoodT T15 6 Y) (hs : ∀ k (i j : Fin 4), i ≠ 0 → j ≠ 0 → 0 ≤ Y i k * Y j k)
    (hd : ∀ k, Y 0 k * Y 3 k = 0) :
    ∃ Y' : Mat, ∃ k : Fin 5, NF15 Y' k ∧ GoodT T15 6 Y' ∧ |Y'.det| = |Y.det| := by
  obtain ⟨Y1, h1, d1⟩ := to_inv hG hs hd
  set u := fun k => decide (Y1 3 k ≠ 0)
  have c1 : 1 ≤ cnt u := by
    refine cnt_pos _ ?_
    by_contra hn
    have hz : ∀ k, Y1 3 k = 0 := fun k => by by_contra h0; exact hn ⟨k, by simpa [u] using h0⟩
    have := norm4 h1.1 3; rw [hz 0, hz 1, hz 2, hz 3] at this; norm_num at this
  have c3 : cnt u ≤ 3 := by
    refine cnt_le3 _ ?_
    by_contra hn
    have hz : ∀ k, Y1 0 k = 0 := fun k => by
      have hu : u k = true := by
        by_contra hu; exact hn ⟨k, by simpa using hu⟩
      have h3 : Y1 3 k ≠ 0 := by simpa [u] using hu
      exact (mul_eq_zero.1 (h1.2.2 k)).resolve_right h3
    have := norm4 h1.1 0; rw [hz 0, hz 1, hz 2, hz 3] at this; norm_num at this
  have : cnt u = 1 ∨ cnt u = 2 ∨ cnt u = 3 := by omega
  rcases this with h | h | h
  · obtain ⟨Y', k, a, b, c⟩ := case_c1 h1 h; exact ⟨Y', k, a, b, c.trans d1⟩
  · obtain ⟨Y', k, a, b, c⟩ := case_c2 h1 h; exact ⟨Y', k, a, b, c.trans d1⟩
  · obtain ⟨Y', k, a, b, c⟩ := case_c3 h1 h; exact ⟨Y', k, a, b, c.trans d1⟩

/-! ## Proposition D1-box, stratum 15 -/

/-- The run fact of stratum 15: each of the five box searches has an accepting tree. -/
def fact15 : Prop := ∀ k : Fin 5, ∃ T, BoxSearch.run (p15 k) (lo15 k) (hi15 k) T = true

lemma tv_smul (c : Fin 4 → ℤ) (Y : Mat) (a : ℝ) (ha : 0 ≤ a) : tv c (a • Y) = a * tv c Y := by
  unfold tv; rw [Finset.mul_sum]; congr 1; ext k
  rw [← abs_of_nonneg ha, ← abs_mul, abs_of_nonneg ha, Finset.mul_sum]; congr 2; ext r
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

theorem s15_det {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (he : frameLat B X = stratumLat 15)
    (hrun : fact15) : 6 * (81 / 100) < |X.det| := by
  obtain ⟨hG, hd, hs, hz⟩ := frame15 hB hX he
  obtain ⟨Y, k, hN, hG', hd'⟩ := reduce15 hG hs hz
  obtain ⟨hXs, hbox, hA⟩ := realise15 hN
  obtain ⟨-, -, -, -, -, -, -, hC, hW⟩ := s15_data
  obtain ⟨hwf, hlo, hhi, hbnd, hth⟩ := hW k
  obtain ⟨T, hT⟩ := hrun k
  have hv : (par15 Y k).length = 8 := by fin_cases k <;> rfl
  have hF : Feas (p15 k) (par15 Y k) := by
    refine ⟨hA, fun c hc => ?_⟩
    have := hC k; simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    obtain ⟨d, hdT, hcd⟩ := this c hc
    have key : tv c Y = tv (toV d) Y := by
      rcases hcd with rfl | rfl
      · rfl
      · exact tv_neg _ _
    have h12 := hG'.2 d hdT
    have e : ∑ j : Fin 4, |∑ r : Fin 4, (c r : ℝ) * Xs (p15 k) (par15 Y k) r j| = 960 * tv c Y := by
      rw [hXs, ← tv_smul c Y 960 (by norm_num)]; rfl
    rw [e, key, hbnd]; push_cast; linarith
  have := run_sound hwf hT hlo hhi _ hv hbox hF
  rw [hXs, hth, Matrix.det_smul, Fintype.card_fin, abs_mul, hd', hd] at this
  norm_num at this
  linarith

/-- **Proposition D1-box, stratum 15** [Lean, from the run fact `fact15`]. -/
theorem prop_D1_s15 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (hst : InStratum B X 15)
    (hrun : fact15) : 81 / 100 < |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hd := abs_det_frame hB.1 hY he
  have := s15_det hB hY he hrun
  rw [hd, s15_data.1] at this
  push_cast at this
  linarith

end CrossPolytope

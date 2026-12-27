import CrossPolytope.Frames

/-!
# Lemma A-config (paper §5.1)

Let `W` be a set of vectors of `{-1, 0, 1}⁴` whose first nonzero entry is positive, containing `e₁, …, e₄`,
such that every `4 × 4` matrix with rows in `W` has determinant `0` or `±1`. Then `|W| ≤ 10`.

The proof is a backtracking search over the `36` other such vectors (`noExt`), run by the kernel. A node is a
list `W` and a list `cs` of candidates; adding `x` keeps only the candidates `c` with `|det(a, b, x, c)| ≤ 1`
for all `a, b ∈ W`. The search visits 5 249 nodes. `noExt_sound` shows that `noExt k W cs = true` excludes
every good extension of `W` by `k` elements of `cs` taken in list order.
-/

namespace CrossPolytope.IndexOne

/-- Integer vectors. -/
abbrev IV := Fin 4 → ℤ

/-- The determinant of the matrix with rows `a, b, c, d`. -/
def d4 (a b c d : IV) : ℤ :=
  a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) + b 3 * (c 1 * d 2 - c 2 * d 1)) -
  a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0)) +
  a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 1 - c 1 * d 0)) -
  a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0))

theorem d4_eq (a b c d : IV) : d4 a b c d = (Matrix.of ![a, b, c, d]).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, d4]
  simp
  ring

/-- All `4 × 4` determinants of rows from `L` are `0` or `±1`. -/
def GoodL (L : List IV) : Prop := ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, |d4 a b c d| ≤ 1

theorem GoodL.mono {L L' : List IV} (h : GoodL L) (hs : ∀ a ∈ L', a ∈ L) : GoodL L' :=
  fun a ha b hb c hc d hd => h a (hs a ha) b (hs b hb) c (hs c hc) d (hs d hd)

/-- The filter of the search. -/
def okp (W : List IV) (x c : IV) : Bool := W.all fun a => W.all fun b => decide (|d4 a b x c| ≤ 1)

/-- One level of the search: try every candidate as the next element. -/
def noExtAux (rec : List IV → List IV → Bool) (W : List IV) : List IV → Bool
  | [] => true
  | x :: cs => rec (W ++ [x]) (cs.filter (okp W x)) && noExtAux rec W cs

/-- `noExt k W cs = true`: no good extension of `W` by `k` candidates of `cs` (in list order). -/
def noExt : ℕ → List IV → List IV → Bool
  | 0, _, _ => false
  | k + 1, W, cs => noExtAux (noExt k) W cs

theorem okp_of_good {W T : List IV} {x c : IV} (h : GoodL (W ++ x :: T)) (hc : c ∈ T) : okp W x c = true := by
  simp only [okp, List.all_eq_true, decide_eq_true_eq]
  intro a ha b hb
  exact h a (by simp [ha]) b (by simp [hb]) x (by simp) c (by simp [hc])

theorem noExt_sound : ∀ (k : ℕ) (W cs T : List IV), noExt k W cs = true → T.Sublist cs → T.length = k →
    GoodL (W ++ T) → False := by
  intro k
  induction k with
  | zero => intro W cs T h; simp [noExt] at h
  | succ k ih =>
    intro W cs
    induction cs with
    | nil => intro T _ hT hl; simp at hT; subst hT; simp at hl
    | cons x cs ihc =>
      intro T h hT hl hg
      simp only [noExt, noExtAux, Bool.and_eq_true] at h
      cases hT with
      | cons _ hT' => exact ihc T (by simpa [noExt] using h.2) hT' hl hg
      | cons_cons _ hT' =>
        rename_i T'
        refine ih (W ++ [x]) _ T' h.1 ?_ (by simpa using hl) (by simpa using hg)
        have : T'.filter (okp W x) = T' := List.filter_eq_self.2 fun c hc => okp_of_good hg hc
        rw [← this]
        exact hT'.filter _

/-- `e₁, …, e₄`. -/
def unitL : List IV := [![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- The other `36` vectors of `{-1, 0, 1}⁴` whose first nonzero entry is positive. -/
def cands : List IV :=
  [![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, -1, -1], ![0, 1, -1, 0], ![0, 1, -1, 1], ![0, 1, 0, -1],
   ![0, 1, 0, 1], ![0, 1, 1, -1], ![0, 1, 1, 0], ![0, 1, 1, 1], ![1, -1, -1, -1], ![1, -1, -1, 0],
   ![1, -1, -1, 1], ![1, -1, 0, -1], ![1, -1, 0, 0], ![1, -1, 0, 1], ![1, -1, 1, -1], ![1, -1, 1, 0],
   ![1, -1, 1, 1], ![1, 0, -1, -1], ![1, 0, -1, 0], ![1, 0, -1, 1], ![1, 0, 0, -1], ![1, 0, 0, 1],
   ![1, 0, 1, -1], ![1, 0, 1, 0], ![1, 0, 1, 1], ![1, 1, -1, -1], ![1, 1, -1, 0], ![1, 1, -1, 1],
   ![1, 1, 0, -1], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, -1], ![1, 1, 1, 0], ![1, 1, 1, 1]]

/-- The finite computation (5 249 nodes): `e₁, …, e₄` have no good extension by `7` candidates. -/
theorem noExt_seven : noExt 7 unitL cands = true := by decide +kernel

/-- The first nonzero entry is positive. -/
def LexPos (q : IV) : Prop :=
  0 < q 0 ∨ (q 0 = 0 ∧ (0 < q 1 ∨ (q 1 = 0 ∧ (0 < q 2 ∨ (q 2 = 0 ∧ 0 < q 3)))))

instance (q : IV) : Decidable (LexPos q) := by unfold LexPos; infer_instance

theorem mem_canon : ∀ c ∈ box 1, LexPos c → c ∈ unitL ∨ c ∈ cands := by decide +kernel

theorem cands_nodup : cands.Nodup := by decide +kernel

theorem unit_not_cands : ∀ c ∈ unitL, c ∉ cands := by decide +kernel

/-- **Lemma A-config.** -/
theorem config_card {W : Finset IV} (hW : ∀ c ∈ W, c ∈ box 1 ∧ LexPos c) (hE : ∀ c ∈ unitL, c ∈ W)
    (hg : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, |d4 a b c d| ≤ 1) : W.card ≤ 10 := by
  by_contra hlt
  push Not at hlt
  set T := cands.filter (· ∈ W)
  have hT : T.Sublist cands := List.filter_sublist
  have hTn : T.Nodup := cands_nodup.filter _
  -- `W ⊆ unitL ∪ T`, so `|T| ≥ |W| - 4 ≥ 7`
  have hsub : W ⊆ unitL.toFinset ∪ T.toFinset := by
    intro c hc
    rcases mem_canon c (hW c hc).1 (hW c hc).2 with h | h
    · simp [h]
    · simp [T, h, hc]
  have hcard : 7 ≤ T.length := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le unitL.toFinset T.toFinset
    have h3 : unitL.toFinset.card = 4 := by decide
    rw [List.toFinset_card_of_nodup hTn] at h2
    omega
  refine noExt_sound 7 unitL cands (T.take 7) noExt_seven ((List.take_sublist _ _).trans hT)
    (by simp; omega) ?_
  have hmem : ∀ a ∈ unitL ++ T.take 7, a ∈ W := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hE a h
    · simpa [T] using (List.mem_filter.1 (List.mem_of_mem_take h)).2
  exact fun a ha b hb c hc d hd => hg a (hmem a ha) b (hmem b hb) c (hmem c hc) d (hmem d hd)

end CrossPolytope.IndexOne

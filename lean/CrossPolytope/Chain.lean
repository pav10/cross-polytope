import CrossPolytope.Statement
import CrossPolytope.Frames
import CrossPolytope.ZetaAdm
import CrossPolytope.Local
import CrossPolytope.StrataProof
import CrossPolytope.Axis
import CrossPolytope.BLayers
import CrossPolytope.C725
import CrossPolytope.C30
import CrossPolytope.D1S8
import CrossPolytope.D2S910
import CrossPolytope.D2S17
import CrossPolytope.D1S15
import CrossPolytope.D2S14Hand
import CrossPolytope.IndexOneShear

/-!
# The reduction of Theorem Z to named steps

Trust model ("hypotheses first", docs/LEAN.md): every step of the paper that is not yet proved in Lean is a field
of the structure `Steps`, with the paper reference and its tag in the docstring. The theorem
`theorem_Z_of_steps : Steps → TheoremZ` is proved in Lean, with no `sorry` and no axiom beyond Lean's three
standard ones. The fields are removed one by one as their proofs are formalised.

The glue follows the paper's §5 introduction (selection) and §8 (the final contradiction):
`𝓜` is the set of admissible lattices `Λ` with `det Λ = D_pack` that are not of the form `Λ_ζ P`.
If Theorem Z fails, `𝓜` is not empty. The number `N` of pairs of minimal vectors is bounded on `𝓜` by
Lemma frame, so `𝓜` has an element with `N` maximal, a *selected minimiser*. Sections 5–8 show that no
selected minimiser exists.
-/

open Matrix

namespace CrossPolytope

/-- `Λ = ℤ⁴ B ∈ 𝓜`: admissible, `det Λ = D_pack`, and not of the form `Λ_ζ P`. -/
def InM (B : Mat) : Prop :=
  Admissible B ∧ |B.det| = Dpack ∧ ∀ P : Mat, IsSignedPerm P → lat B ≠ lat (Bz ζ * P)

/-- A *selected minimiser*: an element of `𝓜` with `N` maximal (paper §5). -/
def Selected (B : Mat) : Prop := InM B ∧ ∀ B' : Mat, InM B' → N B' ≤ N B

/-- An admissible lattice with a frame in stratum `s`. -/
def FrameIn (B : Mat) (s : Fin 39) : Prop := Admissible B ∧ ∃ X, IsFrame B X ∧ InStratum B X s

/-- The steps of the proof of Theorem Z that are not yet formalised. -/
structure Steps : Prop where
  /-- Mahler's selection theorem [Cite, Ma]: the infimum `D_pack` is attained. -/
  mahler : ∃ B : Mat, Admissible B ∧ |B.det| = Dpack
  /-- Lemma D2-comp910, stratum `9` [Lean+eval]: the mass-box searches of `cases9` close
  (`MassBox.fact9`, evaluated by `lake exe massrun facts 9`; 168 167 570 nodes). -/
  run9 : MassBox.fact9 = true
  /-- Lemma D2-comp910, stratum `10` [Lean+eval]: `MassBox.fact10` (317 365 042 nodes). -/
  run10 : MassBox.fact10 = true
  /-- Lemma D2-comp17 [Lean+eval]: `MassBox.fact17` (46 567 839 nodes). -/
  run17 : MassBox.fact17 = true
  /-- Lemma D2-comp14 [Lean+eval]: the searches of `𝓔₁` and `𝓔₂` with the affine rule of Lemma D2-affine close
  (`MassBox.fact14`, evaluated by `lake exe massrun facts 14`; 122 348 + 451 110 749 nodes). -/
  run14 : MassBox.fact14 = true
  /-- Lemma D1-comp15 [Lean+eval]: the five box searches of stratum `15` have accepting trees
  (`fact15`; witnesses from `scripts/lean_s15_data.py`, checked by `lake exe boxrun15`). -/
  run15 : fact15
  /-- Paper §§6–8 [P+C]: there is no selected minimiser all of whose maximal frames lie in the strata
  `1, 2, 3, 4, 5, 11`. This is Proposition E2-kept (§6), Proposition F-families (§7) and Theorem G-closing
  (§8); it will be split into these as their data are formalised. -/
  remaining : ∀ B : Mat, Selected B →
    (∀ X, IsMaxFrame B X → ∃ s ∈ remainingStrata, InStratum B X s) → False

/-- `N(Λ) ≤ 49⁴` for every lattice of `𝓜` (paper §5 introduction, by Lemma frame). -/
theorem N_le_of_InM {B : Mat} (hB : InM B) : N B ≤ 49 ^ 4 := by
  obtain ⟨X, hX⟩ := exists_maxFrame hB.1.1 (minimiser_frame hB.1 hB.2.1)
  have := ncard_minVecs_le hB.1 hX
  unfold N
  exact (Nat.div_le_self _ _).trans this

/-- If `𝓜` is not empty, then a selected minimiser exists. -/
theorem exists_selected {B : Mat} (hB : InM B) : ∃ B', Selected B' := by
  set S : Set ℕ := N '' {B | InM B}
  have hne : S.Nonempty := ⟨_, B, hB, rfl⟩
  have hbdd : BddAbove S := ⟨49 ^ 4, by rintro _ ⟨B', hB', rfl⟩; exact N_le_of_InM hB'⟩
  obtain ⟨B₀, hB₀, hN⟩ := Nat.sSup_mem hne hbdd
  refine ⟨B₀, hB₀, fun B' hB' => ?_⟩
  rw [hN]
  exact le_csSup hbdd ⟨B', hB', rfl⟩

/-- **Theorem indexone** (§5.1): a selected minimiser has no maximal frame in stratum `0`. -/
theorem index_one {B X : Mat} (hB : Selected B) (hX : IsMaxFrame B X) : ¬ InStratum B X 0 :=
  IndexOne.not_index_one hB.1.1 hB.1.2.1 hB.1.2.2
    (fun B' h1 h2 h3 => hB.2 B' ⟨h1, h2, h3⟩) hX

/-- Every stratum outside `0` and `1, 2, 3, 4, 5, 11` forces `|det| > 81/100` (Table 4). -/
theorem excluded_det (H : Steps) {s : Fin 39} (hs : s ∉ remainingStrata) (h0 : s ≠ 0) {B : Mat}
    (hB : FrameIn B s) : 81 / 100 < |B.det| := by
  rcases table4_cover s hs h0 with h | h | h | h | h | h | h
  · subst h
    obtain ⟨hB', X, hX, hs⟩ := hB
    linarith [prop_C6 hB' hX hs]
  · exact prop_C7_25 (by simpa using h) hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2
  · rcases (by simpa using h : s = 8 ∨ s = 15) with rfl | rfl
    · exact prop_D1_s8 hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2
    · exact prop_D1_s15 hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2 H.run15
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prop_D2_s910 (Or.inl rfl) hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2 H.run9 H.run10
    · exact prop_D2_s910 (Or.inr rfl) hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2 H.run9 H.run10
    · exact prop_D2_s14 hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2 H.run14
    · exact prop_D2_s17 hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2 H.run17
  · linarith [prop_B_layers h hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2]
  · have h1 := prop_B_forced h hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2
    have h2 : ((81 / 100 : ℚ) : ℝ) < (forcedBound s : ℝ) := by exact_mod_cast forcedBound_gt s h
    push_cast at h2
    linarith
  · subst h; linarith [prop_C30 hB.1 hB.2.choose_spec.1 hB.2.choose_spec.2]

/-- **Theorem exclusions** (§5): every maximal frame of a selected minimiser lies in one of the strata
`1, 2, 3, 4, 5, 11`. -/
theorem exclusions (H : Steps) {B X : Mat} (hB : Selected B) (hX : IsMaxFrame B X) :
    ∃ s ∈ remainingStrata, InStratum B X s := by
  obtain ⟨s, hs⟩ := strata hB.1.1 hX.1
  refine ⟨s, ?_, hs⟩
  by_contra hrem
  have h0 : s ≠ 0 := by rintro rfl; exact index_one hB hX hs
  have hlt := excluded_det H hrem h0 ⟨hB.1.1, X, hX.1, hs⟩
  have hle : |B.det| ≤ Dstar := hB.1.2.1 ▸ abs_det_Bζ ▸ Dpack_le zeta_admissible
  have := Dstar_lt_Dplus
  unfold Dplus at this
  linarith [this.2]

/-- `𝓜` is empty. -/
theorem M_empty (H : Steps) {B : Mat} (hB : InM B) : False := by
  obtain ⟨B', hB'⟩ := exists_selected hB
  exact H.remaining B' hB' fun X hX => exclusions H hB' hX

/-- **Theorem Z**, from the named steps. -/
theorem theorem_Z_of_steps (H : Steps) : TheoremZ := by
  have hζ : Admissible (Bz ζ) := zeta_admissible
  have hle : Dpack ≤ Dstar := abs_det_Bζ ▸ Dpack_le hζ
  -- every signed permutation image of `Λ_ζ` is admissible, of determinant `D*`
  have hP : ∀ P : Mat, IsSignedPerm P → Admissible (Bz ζ * P) ∧ |(Bz ζ * P).det| = Dstar :=
    fun P hP => ⟨hP.admissible hζ, by rw [hP.abs_det_mul, abs_det_Bζ]⟩
  -- `D_pack = D*`
  have heq : Dpack = Dstar := by
    by_contra hne
    have hlt : Dpack < Dstar := lt_of_le_of_ne hle hne
    obtain ⟨B, hB, hdet⟩ := H.mahler
    refine M_empty H ⟨hB, hdet, fun P hPs hlat => ?_⟩
    have := abs_det_eq_of_lat_eq hB.1 hlat
    rw [hdet, (hP P hPs).2] at this
    exact hne this
  refine ⟨H.mahler, heq, hP, fun B hB hdet => ?_⟩
  by_contra hnot
  push Not at hnot
  exact M_empty H ⟨hB, hdet.trans heq.symm, fun P hPs => hnot P hPs⟩

/-- The bounds `2/3 ≤ D_pack ≤ D* < 81/100` of paper §5 (Minkowski, §3 and eq:Dplus). -/
theorem Dpack_bounds (H : Steps) : 2 / 3 ≤ Dpack ∧ Dpack ≤ Dstar ∧ Dstar < 81 / 100 := by
  refine ⟨?_, abs_det_Bζ ▸ Dpack_le zeta_admissible, ?_⟩
  · obtain ⟨B, hB, hdet⟩ := H.mahler
    rw [← hdet]; exact two_thirds_le_det hB
  · obtain ⟨h1, h2⟩ := Dstar_lt_Dplus
    linarith

end CrossPolytope

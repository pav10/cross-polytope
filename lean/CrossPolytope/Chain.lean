import CrossPolytope.Statement
import CrossPolytope.Frames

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

/-- The steps of the proof of Theorem Z that are not yet formalised. -/
structure Steps : Prop where
  /-- Paper §3 [P+C]: `Λ_ζ` is admissible (Lemma descent and the `1156` pairs of the set `T`). -/
  zeta_admissible : Admissible (Bz ζ)
  /-- Mahler's selection theorem [Cite, Ma]: the infimum `D_pack` is attained. -/
  mahler : ∃ B : Mat, Admissible B ∧ |B.det| = Dpack
  /-- Paper §2, Proposition perfection [P]: a minimiser is a local minimum, and the minimal vectors of a local
  minimum span `ℝ⁴`; so a minimiser has a frame. -/
  minimiser_frame : ∀ B : Mat, Admissible B → |B.det| = Dpack → ∃ X, IsFrame B X
  /-- Paper §§4–8 [P+C]: there is no selected minimiser. This is Theorem exclusions (§5), Proposition
  E2-kept (§6), Proposition F-families (§7) and Theorem G-closing (§8); it will be split into these as
  their data are formalised. -/
  no_selected : ∀ B : Mat, ¬ Selected B

/-- `N(Λ) ≤ 49⁴` for every lattice of `𝓜` (paper §5 introduction, by Lemma frame). -/
theorem N_le_of_InM (H : Steps) {B : Mat} (hB : InM B) : N B ≤ 49 ^ 4 := by
  obtain ⟨X, hX⟩ := exists_maxFrame hB.1.1 (H.minimiser_frame B hB.1 hB.2.1)
  have := ncard_minVecs_le hB.1 hX
  unfold N
  exact (Nat.div_le_self _ _).trans this

/-- If `𝓜` is not empty, then a selected minimiser exists. -/
theorem exists_selected (H : Steps) {B : Mat} (hB : InM B) : ∃ B', Selected B' := by
  set S : Set ℕ := N '' {B | InM B}
  have hne : S.Nonempty := ⟨_, B, hB, rfl⟩
  have hbdd : BddAbove S := ⟨49 ^ 4, by rintro _ ⟨B', hB', rfl⟩; exact N_le_of_InM H hB'⟩
  obtain ⟨B₀, hB₀, hN⟩ := Nat.sSup_mem hne hbdd
  refine ⟨B₀, hB₀, fun B' hB' => ?_⟩
  rw [hN]
  exact le_csSup hbdd ⟨B', hB', rfl⟩

/-- `𝓜` is empty. -/
theorem M_empty (H : Steps) {B : Mat} (hB : InM B) : False := by
  obtain ⟨B', hB'⟩ := exists_selected H hB
  exact H.no_selected B' hB'

/-- **Theorem Z**, from the named steps. -/
theorem theorem_Z_of_steps (H : Steps) : TheoremZ := by
  have hζ : Admissible (Bz ζ) := H.zeta_admissible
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
  refine ⟨?_, abs_det_Bζ ▸ Dpack_le H.zeta_admissible, ?_⟩
  · obtain ⟨B, hB, hdet⟩ := H.mahler
    rw [← hdet]; exact two_thirds_le_det hB
  · obtain ⟨h1, h2⟩ := Dstar_lt_Dplus
    linarith

end CrossPolytope

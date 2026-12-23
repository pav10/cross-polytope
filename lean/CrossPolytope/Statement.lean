import CrossPolytope.Zeta

/-!
# The statement of Theorem Z (paper Theorem 1.1)

`D_pack = min {det Λ | Λ admissible} = D* = (16 − 9ζ + 6ζ²)/16`, and an admissible lattice `Λ` satisfies
`det Λ = D*` if and only if `Λ = Λ_ζ P` for a signed permutation matrix `P`.
-/

open Matrix

namespace CrossPolytope

/-- Theorem Z. -/
def TheoremZ : Prop :=
  -- the minimum exists
  (∃ B : Mat, Admissible B ∧ |B.det| = Dpack) ∧
  -- and equals `D*`
  Dpack = Dstar ∧
  -- every signed permutation image of `Λ_ζ` is an admissible lattice of determinant `D*`
  (∀ P : Mat, IsSignedPerm P → Admissible (Bz ζ * P) ∧ |(Bz ζ * P).det| = Dstar) ∧
  -- and these are the only ones
  (∀ B : Mat, Admissible B → |B.det| = Dstar →
    ∃ P : Mat, IsSignedPerm P ∧ lat B = lat (Bz ζ * P))

end CrossPolytope

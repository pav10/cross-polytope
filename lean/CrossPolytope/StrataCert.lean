import CrossPolytope.StrataTable
import CrossPolytope.Strata
import CrossPolytope.HNF

/-!
# The kernel-checked certificate of Theorem strata

For every column HNF `H` of index `p = H₀₀H₁₁H₂₂H₃₃ ≤ 24`, the Boolean `checkH H` holds. It says that

* either (*rejection*) some `k` gives `w ≡ k A (mod p)`, `A = adj H`, with `w ≠ 0` and `‖w‖ < p`, so that `w/p` is a
  nonzero point of `{c | cH ∈ ℤ⁴}` in the open cross-polytope;
* or (*match*) a table entry gives a stratum `s` and a signed permutation `P` with `p ∣ A Pᵀ H_s` and
  `p ∣ A_s P H`, so that `{c | cH ∈ ℤ⁴} = Γ_s P`.

All arithmetic is in `ℤ`, with explicit formulas, so that `decide +kernel` evaluates it quickly.
-/

open Matrix

namespace CrossPolytope

/-! ## Explicit integer arithmetic -/

/-- Matrix product, written out. -/
def mul4 (A B : IMat) : IMat :=
  Matrix.of fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

lemma mul4_eq (A B : IMat) : mul4 A B = A * B := by
  ext i j; simp [mul4, Matrix.mul_apply, Fin.sum_univ_four]

/-- `p I`. -/
def scal (p : ℤ) : IMat := Matrix.of fun i j => if i = j then p else 0

/-- All entries divisible by `p`, as a Boolean. -/
def dvdB (p : ℤ) (M : IMat) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => M i j % p == 0

lemma dvdB_iff {p : ℤ} {M : IMat} (h : dvdB p M = true) : ∀ i j, p ∣ M i j := by
  intro i j
  simp only [dvdB, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const] at h
  exact Int.dvd_of_emod_eq_zero (h i j)

/-! ## Signed permutations -/

/-- The 24 permutations of `Fin 4`, in the order of `itertools.permutations`. -/
def permFun : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1],
    ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
    ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0],
    ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

/-- The sign of coordinate `i` for the sign bits `b`. -/
def sgnOf (b : Fin 16) (i : Fin 4) : ℤ := if (b.val >>> i.val) % 2 = 1 then -1 else 1

/-- The integer signed permutation matrix `P i j = sgn i` if `π i = j`. -/
def spermZ (π : Fin 24) (b : Fin 16) : IMat :=
  Matrix.of fun i j => if permFun π i = j then sgnOf b i else 0

/-! ## The checks -/

/-- The lower-triangular matrix with the given entries. -/
def mkH (d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℤ) : IMat :=
  !![d0, 0, 0, 0; a10, d1, 0, 0; a20, a21, d2, 0; a30, a31, a32, d3]

/-- Its adjugate, in closed form. -/
def adjL (d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℤ) : IMat :=
  !![d1 * d2 * d3, 0, 0, 0;
    -a10 * d2 * d3, d0 * d2 * d3, 0, 0;
    d3 * (a10 * a21 - a20 * d1), -a21 * d0 * d3, d0 * d1 * d3, 0;
    -a10 * a21 * a32 + a10 * a31 * d2 + a20 * a32 * d1 - a30 * d1 * d2, d0 * (a21 * a32 - a31 * d2),
      -a32 * d0 * d1, d0 * d1 * d2]

theorem adjL_mul (d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℤ) :
    adjL d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 * mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 =
      scal (d0 * d1 * d2 * d3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjL, mkH, scal, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem mul_adjL (d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℤ) :
    mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 * adjL d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 =
      scal (d0 * d1 * d2 * d3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjL, mkH, scal, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The centred residue of `r` modulo `p`. -/
def center (p r : ℤ) : ℤ := if 2 * (r % p) ≤ p then r % p else r % p - p

/-- The rejection test for one `k`: `w = centre(k · adjL)` is nonzero with `‖w‖ < p`. -/
def rejectK (d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 k0 k1 k2 k3 : ℤ) : Bool :=
  let p := d0 * d1 * d2 * d3
  let w0 := center p (k0 * (d1 * d2 * d3) + k1 * (-a10 * d2 * d3) + k2 * (d3 * (a10 * a21 - a20 * d1)) +
    k3 * (-a10 * a21 * a32 + a10 * a31 * d2 + a20 * a32 * d1 - a30 * d1 * d2))
  let w1 := center p (k1 * (d0 * d2 * d3) + k2 * (-a21 * d0 * d3) + k3 * (d0 * (a21 * a32 - a31 * d2)))
  let w2 := center p (k2 * (d0 * d1 * d3) + k3 * (-a32 * d0 * d1))
  let w3 := center p (k3 * (d0 * d1 * d2))
  (w0 != 0 || w1 != 0 || w2 != 0 || w3 != 0) && decide (|w0| + |w1| + |w2| + |w3| < p)

/-- Rejection: some `k` in the box `∏ [0, dᵢ)` passes `rejectK`. -/
def rejectB (d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℕ) : Bool :=
  (List.range d0).any fun k0 => (List.range d1).any fun k1 => (List.range d2).any fun k2 =>
    (List.range d3).any fun k3 => rejectK d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 k0 k1 k2 k3

/-- Match of `H` (with `A H = H A = p I`) with stratum `s` by the signed permutation `(π, b)`. -/
def entryOK (H A : IMat) (p : ℤ) (s : Fin 39) (π : Fin 24) (b : Fin 16) : Bool :=
  let P := spermZ π b
  decide (p = (stP s : ℤ)) && dvdB p (mul4 (mul4 A Pᵀ) (stH s)) && dvdB p (mul4 (mul4 (stA s) P) H)

/-- The check of one HNF. -/
def checkH (d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 : ℕ) : Bool :=
  rejectB d0 a10 d1 a20 a21 d2 a30 a31 a32 d3 ||
    certTable.any fun e => ([d0, a10, d1, a20, a21, d2, a30, a31, a32, d3] : List ℤ) == e.key &&
      entryOK (mkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3) (adjL d0 a10 d1 a20 a21 d2 a30 a31 a32 d3)
        (d0 * d1 * d2 * d3) e.s e.perm e.bits

/-- All HNFs with diagonal `d₀, d₁, d₂, d₃` pass `checkH`. -/
def quadB (d0 d1 d2 d3 : ℕ) : Bool :=
  (List.range d1).all fun a10 => (List.range d2).all fun a20 => (List.range d2).all fun a21 =>
    (List.range d3).all fun a30 => (List.range d3).all fun a31 => (List.range d3).all fun a32 =>
      checkH d0 a10 d1 a20 a21 d2 a30 a31 a32 d3

/-- The diagonals `(d₀, d₁, d₂, d₃)` of positive integers with product at most 24. -/
def quadList : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range' 1 24).flatMap fun d0 => (List.range' 1 (24 / d0)).flatMap fun d1 =>
    (List.range' 1 (24 / (d0 * d1))).flatMap fun d2 =>
      (List.range' 1 (24 / (d0 * d1 * d2))).map fun d3 => (d0, d1, d2, d3)

theorem mem_quadList {d0 d1 d2 d3 : ℕ} (h0 : 1 ≤ d0) (h1 : 1 ≤ d1) (h2 : 1 ≤ d2) (h3 : 1 ≤ d3)
    (h : d0 * d1 * d2 * d3 ≤ 24) : (d0, d1, d2, d3) ∈ quadList := by
  have e3 : d0 * d1 * d2 ≤ 24 := le_trans (Nat.le_mul_of_pos_right _ h3) h
  have e2 : d0 * d1 ≤ 24 := le_trans (Nat.le_mul_of_pos_right _ h2) e3
  have e1 : d0 ≤ 24 := le_trans (Nat.le_mul_of_pos_right _ h1) e2
  have q1 : d1 ≤ 24 / d0 := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact e2)
  have q2 : d2 ≤ 24 / (d0 * d1) := (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; exact e3)
  have q3 : d3 ≤ 24 / (d0 * d1 * d2) := (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; exact h)
  simp only [quadList, List.mem_flatMap, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  exact ⟨d0, ⟨h0, by omega⟩, d1, ⟨h1, by omega⟩, d2, ⟨h2, by omega⟩, d3, ⟨h3, by omega⟩, rfl, rfl, rfl, rfl⟩

end CrossPolytope

module

public import RamifiedSiegelSeries.FullDiagonal

/-!
# Polynomial continuation from the first row

Each coefficient of the first row, after removing the common scalar,
is a polynomial. The operator polynomials `walkPoly` are independent of
the parameter, so the entire matrix extends polynomially. The construction
does not solve a linear system or divide by any spectral product.

The object with no parameter denominators is `continuedCore`. The common
meromorphic factor is reintroduced only in `continuedM`. At a pole of this
factor the latter definition follows the field convention for division by
zero. It does not assert that the meromorphic matrix has a value at the pole.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Polynomial Finset Matrix

/-- Scalar removed before the first row is completed. -/
def continuedScalar (q : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  if n%2 = 0 then cEvenScalar q u (n/2) else oddScalar q u (n/2)

/-- The spectrum of the polynomial part of the operator. -/
def continuedFactor (q : ℝ) (u : ℂ) (n j : ℕ) : ℂ :=
  if n%2 = 0 then cSpectral q u (n/2) (min j (n-j)) else oddSigned q u (n/2) j

theorem continued_factorization (q : ℝ) (u : ℂ) (n j : ℕ) :
    continuedScalar q u n * continuedFactor q u n j = fullEval q u n j := by
  unfold continuedScalar continuedFactor fullEval
  split <;> rfl

/-- Polynomial coefficients of the first row. The rising column index k
is in the original numbering, before the parity restriction. -/
def continuedCoeff (q : ℝ) (n k : ℕ) : ℂ[X] :=
  let r := k/2
  let N := n/2
  let w := if n%2 = 0 then weight q N r else oddWeight q N r
  let d : ℂ := if n%2 = 0 then 1 else q
  if k%2 = n%2 then
    C (w : ℂ) * ((∏ a ∈ range r, (1 - X * C d⁻¹ * C ((base q : ℂ)^a))) *
      C (cPoch (base q) (grid q N / q : ℝ) r)⁻¹)
  else 0

def continuedRow (q : ℝ) (u : ℂ) (n : ℕ) : CRow n :=
  ∑ k : Fin (n+1), eval u (continuedCoeff q n k) • (LinearMap.proj k : CRow n)

/-- Complete the polynomial first row by the tridiagonal recurrence. -/
def continuedCore (q : ℝ) (u β : ℂ) (n : ℕ) : Square n :=
  Matrix.of fun i k =>
    β^(n+i.val-k.val) * walk q n (continuedRow q u n) (Pi.single k 1) i

/-- The same finite construction with polynomial entries, before specialization. -/
def continuedMatrixPoly (q : ℝ) (β : ℂ) (n : ℕ) (i k : Fin (n+1)) : ℂ[X] :=
  C (β^(n+i.val-k.val)) * ∑ r : Fin (n+1),
    continuedCoeff q n r * C (walkPoly q n i (Pi.single k 1) r)

/-- Restore the common scalar after forming the polynomial matrix. -/
def continuedM (q : ℝ) (u β : ℂ) (n : ℕ) : Square n :=
  continuedScalar q u n • continuedCore q u β n

theorem continuedRow_apply (q : ℝ) (u : ℂ) (n : ℕ) (v : CVec n) :
    continuedRow q u n v = ∑ k : Fin (n+1), eval u (continuedCoeff q n k) * v k := by
  simp only [continuedRow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]

theorem continuedMatrixPoly_eval (q : ℝ) (u β : ℂ) (n : ℕ) (i k : Fin (n+1)) :
    eval u (continuedMatrixPoly q β n i k) = continuedCore q u β n i k := by
  simp only [continuedMatrixPoly, eval_mul, eval_finsetSum, eval_C, continuedCore,
    Matrix.of_apply, walk_apply, continuedRow_apply]

theorem continuedRow_single (q : ℝ) (u : ℂ) (n : ℕ) (k : Fin (n+1)) :
    continuedRow q u n (Pi.single k 1) = eval u (continuedCoeff q n k) := by
  simp [continuedRow_apply, Pi.single_apply, mul_ite]

theorem continuedCore_first (q : ℝ) (u β : ℂ) (n : ℕ) (k : Fin (n+1)) :
    continuedCore q u β n 0 k = β^(n-k.val) * eval u (continuedCoeff q n k) := by
  simp [continuedCore, continuedRow_single]

theorem continuedCore_parity (q : ℝ) (u β : ℂ) (n : ℕ) (i k : Fin (n+1))
    (h : (i.val+k.val)%2 ≠ n%2) : continuedCore q u β n i k = 0 := by
  have hs (j : Fin (n+1)) (hj : j.val%2 ≠ n%2) :
      continuedRow q u n (Pi.single j 1) = 0 := by
    rw [continuedRow_single]
    simp [continuedCoeff, hj]
  rw [continuedCore, Matrix.of_apply, walk_parity q hs i k h, mul_zero]

theorem continued_parity (q : ℝ) (u β : ℂ) (n : ℕ) (i k : Fin (n+1))
    (h : (i.val+k.val)%2 ≠ n%2) : continuedM q u β n i k = 0 := by
  rw [continuedM, Matrix.smul_apply, continuedCore_parity q u β n i k h, smul_zero]

variable {q : ℝ} {u β : ℂ} {n j : ℕ}

theorem continuedCoeff_even (q : ℝ) (u : ℂ) (N i : ℕ) :
    eval u (continuedCoeff q (2*N) (2*i)) =
      (weight q N i : ℂ) * (cPoch (base q) u i / cPoch (base q) (grid q N / q : ℝ) i) := by
  simp only [continuedCoeff, show 2*N%2 = 0 by omega, show 2*i%2 = 0 by omega,
    show 2*N/2 = N by omega, show 2*i/2 = i by omega, ite_true, eval_mul, eval_C,
    eval_prod, eval_sub, eval_one, eval_X, inv_one, mul_one, div_eq_mul_inv]
  rfl

theorem continuedCoeff_odd (q : ℝ) (u : ℂ) (N i : ℕ) :
    eval u (continuedCoeff q (2*N+1) (2*i+1)) =
      (oddWeight q N i : ℂ) * (cPoch (base q) (u/q) i / cPoch (base q) (grid q N / q : ℝ) i) := by
  simp only [continuedCoeff, show (2*N+1)%2 = 1 by omega, show (2*i+1)%2 = 1 by omega,
    show (2*N+1)/2 = N by omega, show (2*i+1)/2 = i by omega, ite_true,
    one_ne_zero, ite_false, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X, div_eq_mul_inv]
  rfl

/-- First-row evaluation before multiplication by the common scalar. -/
theorem continuedRow_eigen (hq : 1 < q) (u : ℂ) (hj : j ≤ n) :
    continuedRow q u n (cFullCol q 1 n j) = continuedFactor q u n j * cFullCol q 1 n j 0 := by
  have hp : (∃ N, n = 2*N) ∨ (∃ N, n = 2*N+1) := by
    by_cases h : n%2 = 0
    · exact .inl ⟨n/2, by omega⟩
    · exact .inr ⟨n/2, by omega⟩
  rw [continuedRow_apply]
  simp only [cFullCol, one_pow, one_mul, fullCol, cut, Fin.val_zero]
  symm
  rcases hp with ⟨N, rfl⟩ | ⟨N, rfl⟩
  · rw [continuedFactor, ite_eq_left (by omega), show 2*N/2 = N by omega, ← even_first_row hq u hj]
    refine Fintype.sum_of_injective (evenIndex N) ?_ _ _ ?_ ?_
    · intro i k he
      have : 2*i.val = 2*k.val := congrArg Fin.val he
      omega
    · intro k hk
      have he : k.val%2 ≠ (2*N)%2 := by
        intro h
        exact hk ⟨⟨k.val/2, by omega⟩, Fin.ext (show 2*(k.val/2) = k.val by omega)⟩
      simp only [continuedCoeff, ite_eq_right he, eval_zero, zero_mul]
    · intro i
      simp only [evenIndex, continuedCoeff_even]
  · rw [continuedFactor, ite_eq_right (by omega), show (2*N+1)/2 = N by omega,
      ← odd_first_row hq u hj]
    refine Fintype.sum_of_injective
      (fun i : Fin (N+1) => (⟨2*i.val+1, by omega⟩ : Fin (2*N+1+1))) ?_ _ _ ?_ ?_
    · intro i k he
      have : 2*i.val+1 = 2*k.val+1 := congrArg Fin.val he
      omega
    · intro k hk
      have he : k.val%2 ≠ (2*N+1)%2 := by
        intro h
        exact hk ⟨⟨k.val/2, by omega⟩, Fin.ext (show 2*(k.val/2)+1 = k.val by omega)⟩
      simp only [continuedCoeff, ite_eq_right he, eval_zero, zero_mul]
    · intro i
      simp only [continuedCoeff_odd]

theorem continuedCore_eigen (hq : 1 < q) (u β : ℂ) (hj : j ≤ n) :
    continuedCore q u β n *ᵥ cFullCol q β n j =
      (β^n * continuedFactor q u n j) • cFullCol q β n j := by
  funext i
  trans β^(n+i.val) * walk q n (continuedRow q u n) (cFullCol q 1 n j) i
  · rw [walk_apply]
    have ht := row_expansion ((continuedRow q u n).comp (walkPoly q n i)) (cFullCol q 1 n j)
    rw [LinearMap.comp_apply] at ht
    rw [ht]
    simp only [continuedCore, Matrix.mulVec, dotProduct, Matrix.of_apply, walk_apply,
      LinearMap.comp_apply, cFullCol, one_pow, one_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (show k.val ≤ n+i.val by omega)]
  · rw [walk_eigen hq hj (continuedRow_eigen hq u hj), pow_add]
    simp only [Pi.smul_apply, smul_eq_mul, cFullCol, one_pow, one_mul]
    ring

theorem continued_eigen (hq : 1 < q) (u β : ℂ) (hj : j ≤ n) :
    continuedM q u β n *ᵥ cFullCol q β n j =
      (β^n * fullEval q u n j) • cFullCol q β n j := by
  rw [continuedM, smul_mulVec, continuedCore_eigen hq u β hj, smul_smul, mul_left_comm,
    continued_factorization]

private theorem conjugate (hq : 1 < q) (hβ : β ≠ 0) (A : Square n) (f : ℕ → ℂ)
    (he : ∀ j : ℕ, j ≤ n → A *ᵥ cFullCol q β n j = (β^n * f j) • cFullCol q β n j) :
    (fullK q β n)⁻¹ * A * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * f j) := by
  have h : A * fullK q β n =
      fullK q β n * Matrix.diagonal (fun j : Fin (n+1) => β^n * f j) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have e := congrFun (he j (Nat.le_of_lt_succ j.isLt)) i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at e
    exact e
  rw [Matrix.mul_assoc, h, Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (fullK_isUnit hq hβ n))]

theorem continuedCore_diagonalization (hq : 1 < q) (hβ : β ≠ 0) (u : ℂ) (n : ℕ) :
    (fullK q β n)⁻¹ * continuedCore q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * continuedFactor q u n j) :=
  conjugate hq hβ _ _ fun _ hj => continuedCore_eigen hq u β hj

theorem continued_diagonalization (hq : 1 < q) (hβ : β ≠ 0) (u : ℂ) (n : ℕ) :
    (fullK q β n)⁻¹ * continuedM q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullEval q u n j) :=
  conjugate hq hβ _ _ fun _ hj => continued_eigen hq u β hj

theorem continuedFactor_inversion (q : ℝ) (hu : u ≠ 0) (n j : ℕ) :
    continuedFactor q u n j * continuedFactor q u⁻¹ n j =
      continuedFactor q u n 0 * continuedFactor q u⁻¹ n 0 := by
  unfold continuedFactor
  split
  · rw [cSpectral_inversion _ _ _ _ hu, min_eq_left (Nat.zero_le _)]
  · rw [oddSigned_inversion _ _ _ _ hu]
    simp [oddSigned]

theorem continuedCore_inversion (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0) (n : ℕ) :
    continuedCore q u β n * continuedCore q u⁻¹ β n =
      ((β^n * continuedFactor q u n 0) * (β^n * continuedFactor q u⁻¹ n 0)) • (1 : Square n) := by
  apply Matrix.mulVecLin_injective
  apply (cFullBasis hq hβ n).ext
  intro j
  have hj := Nat.le_of_lt_succ j.isLt
  rw [cFullBasis_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec,
    continuedCore_eigen hq u⁻¹ β hj, mulVec_smul, continuedCore_eigen hq u β hj, smul_smul,
    smul_mulVec, one_mulVec, mul_comm (β^n * continuedFactor _ _ _ _), mul_mul_mul_comm,
    continuedFactor_inversion _ hu, mul_mul_mul_comm]

theorem continued_inversion (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0) (n : ℕ) :
    continuedM q u β n * continuedM q u⁻¹ β n =
      ((β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n)) • (1 : Square n) := by
  rw [continuedM, continuedM, Matrix.smul_mul, Matrix.mul_smul, continuedCore_inversion hq hβ hu,
    smul_smul, smul_smul, ← fullEval_zero hq hu, ← fullEval_zero hq (inv_ne_zero hu),
    ← continued_factorization, ← continued_factorization]
  congr 1
  ring

/-- On the regular locus, equality with the terminating matrix follows
by applying both matrices to the same complete basis. -/
theorem continued_eq_fullM_of (hq : 1 < q) (he : FullEigen q u n) (β : ℂ) :
    continuedM q u β n = fullM q u β n := by
  have h : continuedM q u 1 n = fullM q u 1 n := by
    apply Matrix.mulVecLin_injective
    apply (cFullBasis hq one_ne_zero n).ext
    intro j
    have hj := Nat.le_of_lt_succ j.isLt
    rw [cFullBasis_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      continued_eigen hq u 1 hj, fullM_eigen_of he 1 hj]
  ext i k
  trans β^(n+i.val-k.val) * continuedM q u 1 n i k
  · simp only [continuedM, continuedCore, Matrix.smul_apply, Matrix.of_apply,
      one_pow, one_mul, smul_eq_mul]
    ring
  · rw [h]
    simp only [fullM, Matrix.of_apply, one_pow, one_mul]

theorem continuedCoeff_degree (q : ℝ) (n k : ℕ) :
    (continuedCoeff q n k).natDegree ≤ k/2 := by
  dsimp only [continuedCoeff]
  split
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_C_le _ _).trans
      ((natDegree_prod_le _ _).trans ?_))
    trans ∑ _a ∈ range (k/2), (1 : ℕ)
    · refine Finset.sum_le_sum fun a _ => (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (natDegree_mul_C_le _ _).trans
          ((natDegree_mul_C_le _ _).trans natDegree_X.le)
    · simp
  · simp

/-- The completion cannot increase the largest degree in the initial row. -/
theorem continuedMatrixPoly_degree (q : ℝ) (β : ℂ) (n : ℕ) (i k : Fin (n+1)) :
    (continuedMatrixPoly q β n i k).natDegree ≤ n/2 := by
  unfold continuedMatrixPoly
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
  intro r _
  exact (natDegree_mul_C_le _ _).trans ((continuedCoeff_degree q n r).trans (by omega))

private theorem continuedCore_restrict (q : ℝ) (u β : ℂ) (N j : ℕ) (i : Fin (N+1)) :
    ((continuedCore q u β (2*N)).submatrix (evenIndex N) (evenIndex N) *ᵥ cEvenCol q β N j) i =
      (continuedCore q u β (2*N) *ᵥ cFullCol q β (2*N) j) (evenIndex N i) := by
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_of_injective (evenIndex N) ?_ _ _ ?_ ?_
  · intro k l h
    have : 2*k.val = 2*l.val := congrArg Fin.val h
    omega
  · intro k hk
    have h : k.val%2 = 1 := by
      by_contra h'
      exact hk ⟨⟨k.val/2, by omega⟩, Fin.ext (show 2*(k.val/2) = k.val by omega)⟩
    rw [continuedCore_parity _ _ _ _ _ _ (by unfold evenIndex; simp only; omega), zero_mul]
  · intro k
    rfl

/-- The scalar-free completion agrees with the polynomial even block,
including all exceptional parameter values. -/
theorem continuedCore_even (hq : 1 < q) (hβ : β ≠ 0) (u : ℂ) (N : ℕ) :
    (continuedCore q u β (2*N)).submatrix (evenIndex N) (evenIndex N) =
      β^(2*N) • block q u β N := by
  apply Matrix.mulVecLin_injective
  apply (cEvenBasis hq hβ N).ext
  intro j
  have hj : j.val ≤ 2*N := by omega
  rw [cEvenBasis_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, smul_mulVec,
    block_eigen hq hβ u hj, smul_smul]
  funext i
  rw [continuedCore_restrict, continuedCore_eigen hq u β hj, continuedFactor,
    ite_eq_left (by omega), show 2*N/2 = N by omega]
  rfl

theorem continued_even (hq : 1 < q) (hβ : β ≠ 0) (u : ℂ) (N : ℕ) :
    (continuedM q u β (2*N)).submatrix (evenIndex N) (evenIndex N) = M q u β N := by
  change continuedScalar q u (2*N) •
    ((continuedCore q u β (2*N)).submatrix (evenIndex N) (evenIndex N)) = _
  rw [continuedCore_even hq hβ, smul_smul,
    continuedScalar, ite_eq_left (by omega), show 2*N/2 = N by omega, mul_comm, M]

end RamifiedSiegelSeries

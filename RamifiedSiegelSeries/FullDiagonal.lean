module

public import RamifiedSiegelSeries.FirstRows
public import RamifiedSiegelSeries.FullMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Restoring all rows and the diagonal factors

The ungauged spectral equation is the only input from the kernel
recurrence. The change of basis, parameter inversion and restriction to
the even submatrix then follow from finite-dimensional linear algebra.
The shifted-factorial ratio has one expression in all degrees.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Matrix

/-- The complete change of basis with its row factors restored. -/
def fullK (q : ℝ) (β : ℂ) (n : ℕ) : Square n :=
  Matrix.of fun i j => cFullCol q β n j i

/-- All four parity blocks. The exponent is nonnegative since the column number is at most n. -/
def fullM (q : ℝ) (u β : ℂ) (n : ℕ) : Square n :=
  Matrix.of fun i j => β^(n+i.val-j.val) * fullBlock q u n i j

/-- The eigenvalue before multiplication by the common factor `β^n`. -/
def fullEval (q : ℝ) (u : ℂ) (n j : ℕ) : ℂ :=
  if n%2 = 0 then cEvenScalar q u (n/2) * cSpectral q u (n/2) (min j (n-j))
  else oddScalar q u (n/2) * oddSigned q u (n/2) j

/-- Normalization of the constant column. -/
def fullLambdaZero (q : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  if n%2 = 0 then cLambdaZero q u (n/2) else oddLambdaZero q u (n/2)

/-- The common ratio in the original column numbering. -/
def fullRatio (q : ℝ) (u : ℂ) (n j : ℕ) : ℂ :=
  (1/u)^j * cPoch ((q:ℂ)^2) (u*q/(q:ℂ)^n) j / cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j

/-- The spectral equation for the ungauged kernel. -/
def FullEigen (q : ℝ) (u : ℂ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ n → fullBlock q u n *ᵥ cFullCol q 1 n j = fullEval q u n j • cFullCol q 1 n j

variable {q : ℝ} {u β : ℂ} {n N j : ℕ}

@[simp] theorem fullEval_even (q : ℝ) (u : ℂ) (N j : ℕ) :
    fullEval q u (2*N) j = cEvenScalar q u N * cSpectral q u N (min j (2*N-j)) := by
  rw [fullEval, ite_eq_left (by omega), show 2*N/2 = N by omega]

@[simp] theorem fullEval_odd (q : ℝ) (u : ℂ) (N j : ℕ) :
    fullEval q u (2*N+1) j = oddScalar q u N * oddSigned q u N j := by
  rw [fullEval, ite_eq_right (by omega), show (2*N+1)/2 = N by omega]

private theorem parity (n : ℕ) : (∃ N, n = 2*N) ∨ (∃ N, n = 2*N+1) := by
  by_cases h : n%2 = 0
  · exact .inl ⟨n/2, by omega⟩
  · exact .inr ⟨n/2, by omega⟩

/-- The shifted-factorial form is valid on the regular locus of the column ratio. -/
theorem fullEval_poch (hq : 1 < q) (hu : u ≠ 0) (hj : j ≤ n)
    (hden : cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j ≠ 0) :
    fullEval q u n j = fullLambdaZero q u n * fullRatio q u n j := by
  rcases parity n with ⟨N, rfl⟩ | ⟨N, rfl⟩
  · rw [fullEval_even, fullLambdaZero, ite_eq_left (by omega), show 2*N/2 = N by omega]
    exact cEvenScalar_spectral_fold hq hu hj hden
  · have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
    have ha : q / ((q:ℂ)^(2*N+1)*u) = 1 / (u*(q:ℂ)^(2*N)) := by
      rw [pow_succ]
      field_simp
    have hb : u*q / (q:ℂ)^(2*N+1) = u / (q:ℂ)^(2*N) := by
      rw [pow_succ, mul_div_mul_right _ _ hq0]
    rw [ha] at hden
    rw [fullEval_odd, fullLambdaZero, ite_eq_right (by omega), show (2*N+1)/2 = N by omega,
      fullRatio, ha, hb]
    exact oddScalar_spectral_fold hq hu hj hden

theorem fullEval_zero (hq : 1 < q) (hu : u ≠ 0) (n : ℕ) :
    fullEval q u n 0 = fullLambdaZero q u n := by
  rw [fullEval_poch hq hu (Nat.zero_le n) (by simp [cPoch]), fullRatio]
  simp [cPoch]

/-- Parameter inversion pairs each eigenvalue with a product independent of the column. -/
theorem fullEval_inversion (hq : 1 < q) (hu : u ≠ 0) (n j : ℕ) :
    fullEval q u n j * fullEval q u⁻¹ n j =
      fullLambdaZero q u n * fullLambdaZero q u⁻¹ n := by
  rw [← fullEval_zero hq hu, ← fullEval_zero hq (inv_ne_zero hu)]
  unfold fullEval
  split
  · rw [mul_mul_mul_comm, cSpectral_inversion _ _ _ _ hu, mul_mul_mul_comm, min_eq_left (Nat.zero_le _)]
  · rw [mul_mul_mul_comm, oddSigned_inversion _ _ _ _ hu, mul_mul_mul_comm]
    simp [oddSigned]

theorem fullK_isUnit (hq : 1 < q) (hβ : β ≠ 0) (n : ℕ) : IsUnit (fullK q β n) :=
  Matrix.linearIndependent_col_iff_isUnit.mp (cFullCol_independent hq hβ n)

/-- Multiplication by the diagonal factors transfers the column identities.
This equality needs no division by a power of β. -/
theorem fullM_eigen_of (he : FullEigen q u n) (β : ℂ) (hj : j ≤ n) :
    fullM q u β n *ᵥ cFullCol q β n j =
      (β^n * fullEval q u n j) • cFullCol q β n j := by
  funext i
  trans β^(n+i.val) * (fullBlock q u n *ᵥ cFullCol q 1 n j) i
  · simp only [fullM, Matrix.mulVec, dotProduct, Matrix.of_apply, cFullCol, one_pow,
      one_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (show k.val ≤ n+i.val by omega)]
  · rw [he j hj, pow_add]
    simp only [Pi.smul_apply, smul_eq_mul, cFullCol, one_pow, one_mul]
    ring

theorem fullM_eigen_poch_of (hq : 1 < q) (hu : u ≠ 0) (he : FullEigen q u n) (β : ℂ)
    (hj : j ≤ n) (hden : cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j ≠ 0) :
    fullM q u β n *ᵥ cFullCol q β n j =
      (β^n * fullLambdaZero q u n * fullRatio q u n j) • cFullCol q β n j := by
  rw [fullM_eigen_of he β hj, fullEval_poch hq hu hj hden, mul_assoc]

theorem fullM_mul_K_of (he : FullEigen q u n) (β : ℂ) :
    fullM q u β n * fullK q β n =
      fullK q β n * Matrix.diagonal (fun j : Fin (n+1) => β^n * fullEval q u n j) := by
  ext i j
  have h := congrFun (fullM_eigen_of he β (Nat.le_of_lt_succ j.isLt)) i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm] at h
  rw [Matrix.mul_diagonal]
  exact h

theorem full_diagonalization_of (hq : 1 < q) (hβ : β ≠ 0) (he : FullEigen q u n) :
    (fullK q β n)⁻¹ * fullM q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullEval q u n j) := by
  rw [Matrix.mul_assoc, fullM_mul_K_of he, Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (fullK_isUnit hq hβ n))]

theorem full_diagonalization_poch_of (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (he : FullEigen q u n) (hden : ∀ j : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j.val ≠ 0) :
    (fullK q β n)⁻¹ * fullM q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullLambdaZero q u n * fullRatio q u n j) := by
  rw [full_diagonalization_of hq hβ he]
  congr 1
  funext j
  rw [fullEval_poch hq hu (Nat.le_of_lt_succ j.isLt) (hden j), mul_assoc]

theorem fullM_inversion_of (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (he : FullEigen q u n) (hi : FullEigen q u⁻¹ n) :
    fullM q u β n * fullM q u⁻¹ β n =
      ((β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n)) • (1 : Square n) := by
  apply Matrix.mulVecLin_injective
  apply (cFullBasis hq hβ n).ext
  intro j
  have hj := Nat.le_of_lt_succ j.isLt
  rw [cFullBasis_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec,
    fullM_eigen_of hi β hj, mulVec_smul, fullM_eigen_of he β hj, smul_smul,
    smul_mulVec, one_mulVec, mul_comm (β^n * fullEval _ _ _ _), mul_mul_mul_comm,
    fullEval_inversion hq hu, mul_mul_mul_comm]

/-- Even index in the ambient matrix of degree `2N`. -/
def evenIndex (N : ℕ) (i : Fin (N+1)) : Fin (2*N+1) := ⟨2*i.val, by omega⟩

theorem fullM_support (q : ℝ) (u β : ℂ) (n : ℕ) (i k : Fin (n+1))
    (h : i.val%2 ≠ (n-k.val)%2) : fullM q u β n i k = 0 := by
  simp [fullM, fullBlock, Full.kernel, h]

private theorem even_restrict (q : ℝ) (u β : ℂ) (N j : ℕ) (i : Fin (N+1)) :
    ((fullM q u β (2*N)).submatrix (evenIndex N) (evenIndex N) *ᵥ cEvenCol q β N j) i =
      (fullM q u β (2*N) *ᵥ cFullCol q β (2*N) j) (evenIndex N i) := by
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_of_injective (evenIndex N) ?_ _ _ ?_ ?_
  · intro k l h
    have : 2*k.val = 2*l.val := congrArg Fin.val h
    omega
  · intro k hk
    have h : k.val%2 = 1 := by
      by_contra h'
      exact hk ⟨⟨k.val/2, by omega⟩, Fin.ext (show 2*(k.val/2) = k.val by omega)⟩
    rw [fullM_support _ _ _ _ _ _ (by unfold evenIndex; simp only; omega), zero_mul]
  · intro k
    rfl

/-- Agreement with the even matrix constructed independently from the symmetric kernel. -/
theorem fullM_even_of (hq : 1 < q) (hβ : β ≠ 0) (he : FullEigen q u (2*N)) :
    (fullM q u β (2*N)).submatrix (evenIndex N) (evenIndex N) = M q u β N := by
  apply Matrix.mulVecLin_injective
  apply (cEvenBasis hq hβ N).ext
  intro j
  have hj : j.val ≤ 2*N := by omega
  rw [cEvenBasis_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    M_eigen_product hq hβ u hj]
  funext i
  rw [even_restrict, fullM_eigen_of he β hj, fullEval_even, ← mul_assoc]
  rfl

end RamifiedSiegelSeries

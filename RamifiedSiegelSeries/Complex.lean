module

public import RamifiedSiegelSeries.ComplexBasis
public import RamifiedSiegelSeries.Operator
public import RamifiedSiegelSeries.Normalization
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The complex even block

Specialization of an identity in ℝ[X] permits every complex spectral
parameter. The diagonal factors β^(2i) and the common scalar are then
restored. Matrix indices refer to half the row or column number in the
original even block. The eigenvector index j is not halved.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Polynomial Finset Matrix

abbrev Square (N : ℕ) := Matrix (Fin (N+1)) (Fin (N+1)) ℂ

def specialize (u : ℂ) : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom u

@[simp] theorem specialize_C (u : ℂ) (a : ℝ) : specialize u (C a) = (a : ℂ) :=
  eval₂_C Complex.ofRealHom u

@[simp] theorem specialize_X (u : ℂ) : specialize u X = u :=
  eval₂_X Complex.ofRealHom u

@[simp] theorem specialize_spectral (q : ℝ) (u : ℂ) (N j : ℕ) :
    specialize u (spectralPoly q N j) = cSpectral q u N j := by
  unfold spectralPoly cSpectral Normalization.spectral
  rw [map_prod]
  refine prod_congr rfl fun k _ => ?_
  split <;> simp [div_eq_mul_inv]

/-- Polynomial block conjugated by diag(β^(2i)). -/
def block (q : ℝ) (u β : ℂ) (N : ℕ) : Square N :=
  Matrix.of fun i k =>
    β ^ (2*i.val) / β ^ (2*k.val) * specialize u (entry q N i k)

/-- Square change of basis, columns 0 through N of the restricted matrix. -/
def K (q : ℝ) (β : ℂ) (N : ℕ) : Square N :=
  Matrix.of fun i j => cEvenCol q β N j i

/-- Overall scalar restored. The denominator must be nonzero when
interpreting this formula as a specialization of the meromorphic matrix. -/
def M (q : ℝ) (u β : ℂ) (N : ℕ) : Square N :=
  (β^(2*N) * cEvenScalar q u N) • block q u β N

theorem block_apply {β : ℂ} (hβ : β ≠ 0) (q : ℝ) (u : ℂ) (N j : ℕ) (i : Fin (N+1)) :
    (block q u β N *ᵥ cEvenCol q β N j) i = β^(2*i.val) * specialize u (rowValue q N i j) := by
  simp only [block, mulVec, dotProduct, Matrix.of_apply, cEvenCol, rowValue, map_sum, map_mul,
    specialize_C, mul_sum]
  apply sum_congr rfl
  intro k _
  field_simp

theorem block_eigen {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0)
    (u : ℂ) {N j : ℕ} (hj : j ≤ 2*N) :
    block q u β N *ᵥ cEvenCol q β N j =
      cSpectral q u N (min j (2*N-j)) • cEvenCol q β N j := by
  funext i
  rw [block_apply hβ, diagonal_polynomial hq i hj, map_mul, specialize_C, specialize_spectral]
  simp only [Pi.smul_apply, smul_eq_mul, cEvenCol]
  ring

theorem M_eigen_product {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0)
    (u : ℂ) {N j : ℕ} (hj : j ≤ 2*N) :
    M q u β N *ᵥ cEvenCol q β N j =
      (β^(2*N) * cEvenScalar q u N * cSpectral q u N (min j (2*N-j))) •
        cEvenCol q β N j := by
  rw [M, smul_mulVec, block_eigen hq hβ u hj, smul_smul]

/-- The shifted-factorial eigenvalue in the original column numbering. -/
theorem M_eigen {q : ℝ} (hq : 1 < q) {u β : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    {N j : ℕ} (hj : j ≤ 2*N)
    (hden : cPoch ((q:ℂ)^2) (q / ((q:ℂ)^(2*N)*u)) j ≠ 0) :
    M q u β N *ᵥ cEvenCol q β N j =
      (β^(2*N) * cLambdaZero q u N * cLambdaRatio q u N j) • cEvenCol q β N j := by
  rw [M_eigen_product hq hβ u hj, mul_assoc, cEvenScalar_spectral_fold hq hu hj hden, mul_assoc]

/-- The change of basis diagonalizes the entire block simultaneously. -/
theorem M_mul_K {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0)
    (u : ℂ) (N : ℕ) :
    M q u β N * K q β N =
      K q β N * Matrix.diagonal (fun j : Fin (N+1) =>
        β^(2*N) * cEvenScalar q u N * cSpectral q u N j) := by
  ext i j
  have he := congrFun (M_eigen_product hq hβ u (show j.val ≤ 2*N by omega)) i
  rw [min_eq_left (show j.val ≤ 2*N-j.val by omega), Pi.smul_apply, smul_eq_mul, mul_comm] at he
  rw [Matrix.mul_diagonal]
  exact he

/-- Inversion of the polynomial block, with no exclusions at the
removable singularities and no division by a spectral factor. -/
theorem block_inversion {q : ℝ} (hq : 1 < q) {β u : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    (N : ℕ) :
    block q u β N * block q u⁻¹ β N =
      (cSpectral q u N 0 * cSpectral q u⁻¹ N 0) • (1 : Square N) := by
  apply Matrix.mulVecLin_injective
  apply (cEvenBasis hq hβ N).ext
  intro j
  have hj : j.val ≤ 2*N := by omega
  rw [cEvenBasis_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec,
    block_eigen hq hβ u⁻¹ hj, mulVec_smul, block_eigen hq hβ u hj, smul_smul,
    mul_comm, cSpectral_inversion _ _ _ _ hu, smul_mulVec, one_mulVec]

end RamifiedSiegelSeries

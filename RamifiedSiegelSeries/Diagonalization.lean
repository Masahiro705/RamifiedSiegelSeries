module

public import RamifiedSiegelSeries.Original
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Conjugation by the q-Krawtchouk matrix -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix

theorem K_isUnit {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0) (N : ℕ) :
    IsUnit (K q β N) :=
  Matrix.linearIndependent_col_iff_isUnit.mp (cEvenCol_independent hq hβ N)

/-- Diagonalization in the product form. The factor shared by all columns
is the only possible source of poles in the continued even matrix. -/
theorem diagonalization {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0)
    (u : ℂ) (N : ℕ) :
    (K q β N)⁻¹ * M q u β N * K q β N =
      Matrix.diagonal (fun j : Fin (N+1) =>
        β^(2*N) * cEvenScalar q u N * cSpectral q u N j) := by
  rw [Matrix.mul_assoc, M_mul_K hq hβ, Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (K_isUnit hq hβ N))]

/-- Diagonalization with the shifted factorials before canceling
the removable singularities of the ratios. -/
theorem diagonalization_poch {q : ℝ} (hq : 1 < q) {u β : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    (N : ℕ) (hden : ∀ j : Fin (N+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^(2*N)*u)) j.val ≠ 0) :
    (K q β N)⁻¹ * M q u β N * K q β N =
      Matrix.diagonal (fun j : Fin (N+1) =>
        β^(2*N) * cLambdaZero q u N * cLambdaRatio q u N j) := by
  rw [diagonalization hq hβ]
  congr 1
  funext j
  rw [mul_assoc, cEvenScalar_spectral hq hu (Nat.le_of_lt_succ j.isLt) (hden j), mul_assoc]

end RamifiedSiegelSeries

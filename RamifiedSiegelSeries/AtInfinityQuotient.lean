module

public import RamifiedSiegelSeries.GaussianRules
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Row-space quotient and its spectrum (§14.3)

After removing the common square-root factors, rows of W are
polynomials in q⁻ʳ of degree at most m. The first m+1 left eigenvectors
of H come from the same polynomial space, by the Newton formula for P.
A dimension argument identifies these two row spaces, even when some
of the eigenvalues coincide.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.AtInfinity
open Matrix Finset Polynomial

variable {m n i r : ℕ} {q : ℝ}

def numer (q : ℂ) (r i : ℕ) : ℂ :=
  ∏ k ∈ range i, (q^r-q^k)

theorem numer_ne (hq : 1 < q) (hi : i ≤ r) : numer q r i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro k hk
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
  exact (sub_pos.mpr (pow_lt_pow_right₀ hq ((mem_range.mp hk).trans_le hi))).ne'

theorem numer_zero (q : ℂ) (hi : r < i) : numer q r i = 0 :=
  prod_eq_zero (mem_range.mpr hi) (sub_self _)

theorem numer_fac (hq : 1 < q) (hi : i ≤ r) :
    numer q r i = (q:ℂ)^(∑ k ∈ range i, k) * fac q r / fac q (r-i) := by
  exact (eq_div_iff (fac_ne hq (r-i))).mpr (frame_fac q hi)

theorem gaussian_numer (hq : 1 < q) (r i : ℕ) :
    gaussian q r i = numer q r i / numer q i i :=
  (eq_div_iff (numer_ne hq le_rfl)).mpr (gaussian_prod hq r i)

/-- Row change of basis (14.2), with d = 2m+1. -/
def W (q : ℝ) (m n : ℕ) : Matrix (Fin (min m n + 1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i r => (Real.sqrt q : ℂ)⁻¹ ^ r.val * ((q:ℂ)^r.val)⁻¹ ^ m *
    (gaussian q r.val i.val / gaussian q n i.val)

theorem W_entry (hq : 1 < q) (m n : ℕ) (i : Fin (min m n+1)) (r : Fin (n+1)) :
    W q m n i r = ((Real.sqrt q : ℂ)⁻¹ * ((q:ℂ)^m)⁻¹)^r.val *
      (numer q r.val i.val / numer q n i.val) := by
  rw [W,Matrix.of_apply,gaussian_numer hq,gaussian_numer hq,mul_pow,
    inv_pow,inv_pow,inv_pow,← pow_mul,← pow_mul,mul_comm m r.val,
    div_div_div_cancel_right₀ (numer_ne hq le_rfl)]

/-- First columns of the row-space map. -/
def first (m n : ℕ) : Fin (min m n + 1) → Fin (n+1) :=
  Fin.castLE (by omega)

theorem W_left_unit (hq : 1 < q) (m n : ℕ) :
    IsUnit ((W q m n).submatrix id (first m n)) := by
  have h : ((W q m n).submatrix id (first m n)).IsUpperTriangular := by
    intro i j hij
    rw [submatrix_apply,W_entry hq,numer_zero _ (show (first m n j).val < (id i).val from hij),
      zero_div,mul_zero]
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_isUpperTriangular h,isUnit_iff_ne_zero]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [submatrix_apply,W_entry hq]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (inv_ne_zero (sqrt_ne hq))
    (inv_ne_zero (pow_ne_zero _ (Full.nz hq))))) (div_ne_zero (numer_ne hq le_rfl)
      (numer_ne hq (by omega)))

theorem W_gaussian (q : ℝ) (m n : ℕ) (i : Fin (min m n+1)) (r : Fin (n+1)) :
    W q m n i r = ((Real.sqrt q : ℂ)⁻¹ * ((q:ℂ)^m)⁻¹)^r.val *
      (gaussian q r.val i.val / gaussian q n i.val) := by
  rw [W,Matrix.of_apply,mul_pow,inv_pow,inv_pow,inv_pow,← pow_mul,← pow_mul,mul_comm m r.val]

end RamifiedSiegelSeries.AtInfinity

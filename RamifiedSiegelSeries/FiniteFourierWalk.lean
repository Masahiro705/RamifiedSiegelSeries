module

public import RamifiedSiegelSeries.FiniteFourierMoments
public import RamifiedSiegelSeries.GaussianRules

/-!
# The Gaussian transform of the frame moments

Applying the finite Pascal rule cancels the diagonal term of the frame
recursion. The two remaining terms have coefficients independent of the
frame length. This gives the same walk that occurs in the row basis.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset AtInfinity
open scoped Classical

variable {q : ℝ} {m n i r j a : ℕ}

theorem gaussian_nonzero (hq : 1 < q) (h : a ≤ n) : gaussian q n a ≠ 0 := by
  rw [gaussian, ite_eq_left h]
  exact div_ne_zero (fac_ne hq _) (mul_ne_zero (fac_ne hq _) (fac_ne hq _))

theorem factors_mul (Q : ℂ) (hQ : Q ≠ 0) (n a : ℕ) :
    factors Q (Q^n) a * mobius Q a = ∏ b ∈ range a, (Q^n-Q^b) := by
  unfold factors mobius
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  rw [mul_neg, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hQ), one_mul, neg_sub]

private theorem gaussian_sum (hq : 1 < q) (r : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (r+1+1), gaussian q (r+1) j * f j) =
    ∑ j ∈ range (r+1), gaussian q r j * ((q:ℂ)^j * f j + f (j+1)) := by
  have hv : gaussian q r (r+1) = 0 := ite_eq_right (Nat.not_succ_le_self r)
  have hs (j : ℕ) : gaussian q (r+1) (j+1) * f (j+1) =
      gaussian q r (j+1) * ((q:ℂ)^(j+1)*f (j+1)) + gaussian q r j * f (j+1) := by
    rw [← gaussian_pascal hq (Nat.succ_pos j), Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  rw [sum_range_succ', gaussian_base hq]
  simp_rw [hs, mul_add (gaussian _ _ _)]
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ, sum_range_succ'
    (fun j => gaussian q r j * ((q:ℂ)^j * f j)), hv, gaussian_base hq, pow_zero]
  ring

/-- Gaussian-binomial transform, with an auxiliary parameter a. -/
def rowMoment (Q : ℂ) (m n i r a : ℕ) : ℂ :=
  ∑ j ∈ range (r+1), gaussian Q r j * (moment Q m n i j a / (Q^j)^a)

theorem rowMoment_zero (hq : 1 < q) (hi : i ≤ n) (ha : a ≤ n) (m : ℕ) :
    rowMoment q m n i 0 a = gaussian q (n-i) a / gaussian q n a := by
  have hQ := Full.nz hq
  have hm : mobius q a ≠ 0 := by
    rw [mobius_eq]
    exact mul_ne_zero (by simp) (pow_ne_zero _ hQ)
  have hf : factors q ((q:ℂ)^n) a ≠ 0 :=
    factors_ne (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hq)]; exact hq) ha
  rw [rowMoment, sum_range_one, gaussian_base hq, one_mul, pow_zero, one_pow, div_one,
    moment, frameSum, momentWeight, pow_zero, mul_one, zero_add,
    div_eq_mul_inv ((q:ℂ)^n), ← pow_sub₀ _ hQ hi]
  rw [div_eq_div_iff hf (gaussian_nonzero hq ha)]
  apply mul_right_cancel₀ hm
  rw [mul_right_comm, mul_assoc (gaussian _ _ _), factors_mul _ hQ, factors_mul _ hQ,
    ← gaussian_prod hq (n-i) a, ← gaussian_prod hq n a]
  ring

private theorem rowMoment_aux {Q : ℂ} (hQ : Q ≠ 0) (j a : ℕ) (M x y z : ℂ) :
    Q^j * (x / (Q^j)^a) +
      (M / Q^j * y - Q^j * Q^a * x + Q^j * (Q^a - 1) * z) / (Q^(j+1))^a =
    M / Q^a * (y / (Q^j)^(a+1)) + (1-1/Q^a) * (z / (Q^j)^(a-1)) := by
  rw [pow_succ Q j, mul_pow]
  cases a with
  | zero => simp; ring
  | succ a =>
    rw [Nat.succ_sub_one, pow_succ (Q^j) (a+1), pow_succ (Q^j) a]
    field_simp
    ring

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype K]
    {B : V →ₗ[K] V →ₗ[K] K} {X : Submodule K V}

theorem rowMoment_succ (hq : 1 < q) (hc : (Fintype.card K : ℂ) = q)
    (h : SplitOdd B m) (hx : X ∈ planes B i) (ha : r + a < n) :
    rowMoment q m n i (r+1) a =
    (q:ℂ)^(2*m)/(q:ℂ)^a * rowMoment q m n i r (a+1) +
    (1-1/(q:ℂ)^a) * rowMoment q m n i r (a-1) := by
  unfold rowMoment
  rw [gaussian_sum hq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hs := moment_succ h hx (show j+a < n by have := mem_range.mp hj; omega)
  rw [hc] at hs
  rw [hs, rowMoment_aux (Full.nz hq)]
  ring

/-- The compressed Fourier matrix with normalization q^(-dn/2). -/
def C (q : ℝ) (m n : ℕ) : Square (min m n) :=
  Matrix.of fun i j => entry q (((Real.sqrt q : ℂ)⁻¹ ^ (2*m+1)) ^ n) m n i.val j.val

end RamifiedSiegelSeries.FiniteFourier

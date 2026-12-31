module

public import RamifiedSiegelSeries.Coeff
public import RamifiedSiegelSeries.KernelIdentity

/-! # Commutation of the even kernel

The hypergeometric summand is denoted by `hyp`. Write `a = q^(2N)`,
`x = q^(2i)`, `y = q^(2j)` and `z = q^(-2k)`. Subtracting the two shifted
actions of the even squared tridiagonal operator on `hyp` is a forward
difference in `k`. Its primitive is the antisymmetrization of `cert`.
Both endpoints vanish by the factor `(1-z)(1-a*q^2*z)`. No summand is
divided by a possibly vanishing terminating factor.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

namespace Kernel

variable {q u : ℝ} {N i j k : ℕ}

def cert (q u : ℝ) (N i j k : ℕ) : ℝ :=
  let x := grid q i
  let a := grid q N
  C q a (base q ^ k) * (x/q * hyp q u N i j k -
    q*x*((x-a/q)/(q^2*x-1))*hyp q u N (i+1) j k)

def row (q u : ℝ) (N i j k : ℕ) : ℝ :=
  lower q i * hyp q u N (i-1) j k + middle q N i * hyp q u N i j k +
    upper q N i * hyp q u N (i+1) j k

private lemma step (hq : 1 < q) (u : ℝ) (i k : ℕ) (hj : j ≤ N) :
    C q (grid q N) (base q ^ (k+1)) * hyp q u N i j (k+1) =
      F q u (grid q N) (base q^k) * R u (grid q i) (base q^k) *
      R u (grid q j) (base q^k) * hyp q u N i j k := by
  by_cases h : k < N
  · exact hyp_step hq u i j h
  rw [hyp_symm q u N i j (k+1), hyp_zero hq N i (show j < k+1 by omega), mul_zero]
  rcases (show j ≤ k by omega).eq_or_lt with he | hl
  · rw [he, show R u (grid q k) (base q ^ k) = 0 by
      simp [R, base_pow, (grid_pos hq k).ne']]
    ring
  · rw [hyp_symm q u N i j k, hyp_zero hq N i hl, mul_zero]

private lemma cert_next (hq : 1 < q) (hu : Generic q u) (hj : j ≤ N) (i k : ℕ) :
    cert q u N i j (k+1) =
      let x := grid q i
      let y := grid q j
      let z := base q^k
      F q u (grid q N) z * x/q *
        (R u x z*R u y z - q^2 * B q u x y * R u y z) * hyp q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have s₁ := step hq u i k hj
  have s₂ := step hq u (i+1) k hj
  rw [grid_succ] at s₂
  have s₃ := next_combine (grid_succ_ne hq i) (safe_up hq hu i k) (hyp_up hq hu N i j k)
  simp only [cert]
  rw [mul_sub, mul_left_comm _ (grid q i / q), mul_left_comm _ (q * grid q i * _),
    s₁, s₂]
  rw [show F q u (grid q N) (base q ^ k) * grid q i / q * _ * hyp q u N i j k =
      F q u (grid q N) (base q ^ k) * grid q i / q *
      R u (grid q i) (base q ^ k)*R u (grid q j) (base q ^ k)*hyp q u N i j k -
      q*grid q i*F q u (grid q N) (base q ^ k)*R u (grid q j) (base q ^ k)*
        (B q u (grid q i) (grid q j)*hyp q u N i j k) from ?_]
  · rw [← s₃]; ring
  · field_simp

private lemma row_cert (hq : 1 < q) (hu : Generic q u) (hj : j ≤ N) (i k : ℕ) :
    row q u N i j k + cert q u N i j k - cert q u N i j (k+1) =
      residual q u (grid q N) (grid q i) (grid q j) (base q^k) * hyp q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hz : base q ^ k ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hq0))
  have s := upper_combine hq0 hz (grid_succ_ne hq i) (hyp_up hq hu N i j k)
  rw [cert_next hq hu hj]
  simp only [row, lower, middle, upper, (show ∀ n : ℕ, q^(2*n) = grid q n from fun n ↦ pow_mul q 2 n), cert, residual, M]
  rw [hyp_down hq hu]
  linear_combination s

end Kernel

open Kernel

/-- The even intertwiner, after dividing out its column weight, is bispectral
for the even part of the square of the tridiagonal difference operator. -/
theorem G_comm {q u : ℝ} {N i j : ℕ}
    (hq : 1 < q) (hu : Generic q u) (hi : i ≤ N) (hj : j ≤ N) :
    lower q i * G q u N (i-1) j + middle q N i * G q u N i j + upper q N i * G q u N (i+1) j =
    lower q j * G q u N i (j-1) + middle q N j * G q u N i j + upper q N j * G q u N i (j+1) := by
  have telesc (i j : ℕ) (hj : j ≤ N) :
      lower q i * G q u N (i-1) j + middle q N i * G q u N i j + upper q N i * G q u N (i+1) j =
      ∑ k ∈ range (N+1), residual q u (grid q N) (grid q i) (grid q j) (base q^k) *
        hyp q u N i j k := by
    have he : cert q u N i j (N+1) = 0 := by
      have ha : grid q N*q^2*base q^(N+1) = 1 := by
        rw [mul_comm (grid q N), ← grid_succ, base_pow, mul_inv_cancel₀ (grid_pos hq _).ne']
      simp [cert, C, ha]
    have hs : cert q u N i j 0 = 0 := by simp [cert, C]
    have ht := sum_range_sub (cert q u N i j) (N+1)
    rw [he, hs, sub_zero, sum_sub_distrib] at ht
    simp only [← row_cert hq hu hj i, sum_sub_distrib, sum_add_distrib, row, ← mul_sum, G]
    rw [sub_eq_zero.mp ht, add_sub_cancel_right]
  rw [G_symm q u N i (j-1), G_symm q u N i (j+1), telesc i j hj, G_symm q u N i j,
    telesc j i hi]
  apply sum_congr rfl
  intro k _
  have hq0 := (zero_lt_one.trans hq).ne'
  have hz : base q ^ k ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hq0))
  rw [hyp_symm q u N i j k, residual_symm hq0 hz (safe hq hu i k) (safe hq hu j k)
    (gap hu i j) (gap hu j i)]

end RamifiedSiegelSeries

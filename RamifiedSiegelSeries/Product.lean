module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The spectral product

The eigenvalues of the even block before its common scalar are polynomials
in the parameter. Their shift identity is given in cross-multiplied form,
so it remains usable at every zero of any of the factors.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

open Finset

/-- Polynomial form of the eigenvalue in column `j`, for `j ≤ N`. -/
def spectral (q u : ℝ) (N j : ℕ) : ℝ :=
  ∏ k ∈ range N, if k < N - j then
      (q ^ (2 * k + 1) * u - 1) / (q ^ (2 * k + 1) - 1)
    else (q ^ (2 * k + 1) - u) / (q ^ (2 * k + 1) - 1)

theorem spectral_one {q : ℝ} (hq : 1 < q) (N j : ℕ) : spectral q 1 N j = 1 := by
  apply prod_eq_one
  intro k _
  have hz := sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero (2 * k))).ne'
  simp only [mul_one, ite_self, div_self hz]

theorem spectral_zero_col (q u : ℝ) (N : ℕ) :
    spectral q u N 0 = ∏ k ∈ range N, (q ^ (2 * k + 1) * u - 1) / (q ^ (2 * k + 1) - 1) := by
  refine prod_congr rfl fun k hk ↦ ite_eq_left ?_
  exact mem_range.mp hk

private theorem spectral_zero_shift (q u : ℝ) (N : ℕ) :
    (1 - q * u) * spectral q (q ^ 2 * u) N 0 =
      (1 - q * u * q ^ (2 * N)) * spectral q u N 0 := by
  simp only [spectral_zero_col]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ _ N, ← mul_assoc, ih, Nat.mul_succ, pow_add, pow_succ]
    ring

private theorem spectral_succ_succ (q u : ℝ) (N j : ℕ) :
    spectral q u (N + 1) (j + 1) =
    spectral q u N j * ((q ^ (2 * N + 1) - u) / (q ^ (2 * N + 1) - 1)) := by
  unfold spectral
  rw [prod_range_succ, Nat.succ_sub_succ_eq_sub, ite_eq_right (Nat.not_lt.mpr (Nat.sub_le N j))]

private theorem spectral_shift_aux {q : ℝ} (hq : q ≠ 0) (u : ℝ) {N j : ℕ} (hj : j ≤ N) :
    (1 - q * u) * (1 - q * u / q ^ (2 * N)) * spectral q (q ^ 2 * u) N j =
    (1 - q * u * q ^ (2 * (N - j))) * (1 - q * u / q ^ (2 * (N - j))) * spectral q u N j := by
  induction j generalizing N with
  | zero =>
    rw [Nat.sub_zero, mul_right_comm, spectral_zero_shift, mul_right_comm]
  | succ j ih =>
    cases N with
    | zero => exact absurd hj (Nat.not_succ_le_zero _)
    | succ N =>
      have hstep : (1 - q * u / q ^ (2 * (N + 1))) * (q ^ (2 * N + 1) - q ^ 2 * u) =
          (1 - q * u / q ^ (2 * N)) * (q ^ (2 * N + 1) - u) := by
        rw [Nat.mul_succ, pow_add, pow_succ]
        field_simp
        ring
      rw [spectral_succ_succ, spectral_succ_succ, Nat.succ_sub_succ_eq_sub,
        ← mul_assoc, ← mul_assoc _ (spectral q u _ _), ← ih (Nat.le_of_succ_le_succ hj)]
      calc
        _ = (1 - q * u) * spectral q (q ^ 2 * u) N j *
            ((1 - q * u / q ^ (2 * (N + 1))) * (q ^ (2 * N + 1) - q ^ 2 * u)) /
            (q ^ (2 * N + 1) - 1) := by ring
        _ = _ := by rw [hstep]; ring

/-- The shift equation for the eigenvalue, expressed in terms of the squared
q-Krawtchouk spectral coordinate. -/
theorem spectral_shift {q : ℝ} (hq : 1 < q) (u : ℝ) {N j : ℕ} (hj : j ≤ N) :
    (1 - q * u) * (1 - q * u / q ^ (2 * N)) * spectral q (q ^ 2 * u) N j =
    ((1 - q * u) ^ 2 - q * u / q ^ (2 * N) * (q ^ (2 * N - j) - q ^ j) ^ 2) *
      spectral q u N j := by
  have hq0 := (zero_lt_one.trans hq).ne'
  rw [spectral_shift_aux hq0 u hj]
  congr 1
  rw [show 2 * N - j = 2 * (N - j) + j by omega,
    show 2 * N = 2 * (N - j) + 2 * j by omega, pow_add, pow_add, pow_mul q 2 j]
  field_simp
  ring

end RamifiedSiegelSeries

module

public import RamifiedSiegelSeries.Hyper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! # Shift relations for the summands of the balanced kernel
We avoid dividing by a terminating factor. In particular the first relation
remains valid for `k = i+1`, where the summand with index `i` is already zero
but its upward shift may be nonzero.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Kernel

open Finset

variable {q u : ℝ} {i j N k : ℕ}

def B (q u x y : ℝ) := (x-u*y)/(q^2*u*x-y)
def R (u x z : ℝ) := (1-x*z)/(1-u*x*z)
def C (q a z : ℝ) := (1-z)*(1-a*q^2*z)/z
def F (q u a z : ℝ) := (1-u*q*a*z)*(1-u*q*z)/z

lemma grid_succ (q : ℝ) (i : ℕ) : grid q (i+1) = q^2 * grid q i := by
  unfold grid
  rw [pow_succ']

lemma base_pow (q : ℝ) (i : ℕ) : base q ^ i = (grid q i)⁻¹ := inv_pow _ _

lemma grid_pos (hq : 1 < q) (i : ℕ) : 0 < grid q i :=
  pow_pos (pow_pos (lt_trans zero_lt_one hq) _) _

lemma grid_lt (hq : 1 < q) (h : i < j) : grid q i < grid q j :=
  pow_lt_pow_right₀ (one_lt_pow₀ hq (by decide : 2 ≠ 0)) h

lemma grid_succ_ne (hq : 1 < q) (i : ℕ) : q^2 * grid q i - 1 ≠ 0 := by
  rw [← grid_succ]
  exact sub_ne_zero.mpr (grid_lt hq (Nat.succ_pos i) |>.ne' |>.trans_eq
    (by simp [grid]))

lemma gap (hu : Generic q u) (i j : ℕ) : q^2*u*grid q i - grid q j ≠ 0 := by
  have h := hu (i+1) j
  rw [grid_succ, ← mul_assoc, mul_comm u] at h
  exact sub_ne_zero.mpr h

lemma safe (hq : 1 < q) (hu : Generic q u) (i k : ℕ) :
    1 - u*grid q i*base q^k ≠ 0 := by
  rw [base_pow, ← div_eq_mul_inv]
  apply sub_ne_zero.mpr
  intro h
  exact hu i k (by simpa using (eq_div_iff (grid_pos hq k).ne').mp h |>.symm)

lemma safe_up (hq : 1 < q) (hu : Generic q u) (i k : ℕ) :
    1 - q^2*u*grid q i*base q^k ≠ 0 := by
  have h := safe hq hu (i+1) k
  rwa [grid_succ, ← mul_assoc, mul_comm u] at h

lemma odd_gap (hq : 1 < q) (N i : ℕ) : grid q i - grid q N/q ≠ 0 := by
  have hq0 := (zero_lt_one.trans hq).ne'
  apply sub_ne_zero.mpr
  unfold grid
  rw [Ne, eq_div_iff hq0, ← pow_mul, ← pow_mul, ← pow_succ]
  exact fun h ↦ by
    have := (pow_right_strictMono₀ hq).injective h
    omega

lemma poch_shift (b w : ℝ) (k : ℕ) :
    (1 - w * b^k) * poch b w k = (1 - w) * poch b (w*b) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [poch_succ, poch_succ, pow_succ', ← mul_assoc w b, ← mul_assoc (1-w),
      ← ih]
    ring

lemma u_shift (hq : 1 < q) (hu : Generic q u) (i j : ℕ) :
    poch (base q) (u*grid q (i+1)) j =
      ((1-q^2*u*grid q i) / (1-q^2*u*grid q i*base q^j)) *
      poch (base q) (u*grid q i) j := by
  have hq0 := (zero_lt_one.trans hq).ne'
  rw [grid_succ, ← mul_assoc, mul_comm u, div_mul_eq_mul_div,
    eq_div_iff (safe_up hq hu i j), mul_comm, poch_shift]
  rw [show q^2*u*grid q i*base q = u*grid q i by unfold base; field_simp]

lemma x_shift (hq : 1 < q) (i k : ℕ) :
    (1 - q^2*grid q i*base q^k) * poch (base q) (grid q (i+1)) k =
      (1-q^2*grid q i) * poch (base q) (grid q i) k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  rw [grid_succ, poch_shift,
    show q^2 * grid q i * base q = grid q i by unfold base; field_simp]

lemma hyp_zero (hq : 1 < q) (N j : ℕ) (hi : i < k) : hyp q u N i j k = 0 := by
  have hz : poch (base q) (grid q i) k = 0 := by
    refine prod_eq_zero (mem_range.mpr hi) ?_
    simp [base_pow, (grid_pos hq i).ne']
  simp [hyp, hz]

end RamifiedSiegelSeries.Kernel

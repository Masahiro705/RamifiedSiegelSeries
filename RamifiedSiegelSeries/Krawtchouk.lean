module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# A terminating q-Krawtchouk difference equation

The order of the rows is the one used for the Siegel series. Put `Q = q^n`
and `x = q^(n-i)`. In the Newton polynomials `∏ r < k, (q^r - x)` the
difference operator is bidiagonal. Its diagonal is `Q / q^k - q^k`
and its lowering coefficient is `(q^(k-1) - Q) * (q^k - 1)`.
This gives a telescoping proof including both endpoints.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

open Finset

/-- The Newton polynomial with nodes `1, q, …, q^(k-1)`, leading coefficient `(-1)^k`. -/
def kNewton (q x : ℝ) (k : ℕ) : ℝ :=
  ∏ r ∈ range k, (q ^ r - x)

/-- The coefficient of the Newton polynomial in column `j`. -/
def kCoef (q : ℝ) (n j k : ℕ) : ℝ :=
  ∏ r ∈ range k, (q ^ r - q ^ j) * (q ^ r + q ^ (n - j)) /
    (q ^ r * (q ^ r - q ^ n) * (q ^ (r + 1) - 1))

/-- Partial sum through the term of degree `k`. -/
def kSeries (q : ℝ) (n j : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ range (k + 1), kCoef q n j r * kNewton q x r

/-- The terminating ₃φ₂ with upper parameters `q^j, -q^(n-j), q^(n-i)`,
lower parameters `q^n, 0` and base and argument `1/q`. -/
def P (q : ℝ) (n i j : ℕ) : ℝ :=
  kSeries q n j (q ^ (n - i)) j

/-- The shifted factorial `(a; 1/q)_k`. -/
def kPoch (q a : ℝ) (k : ℕ) : ℝ :=
  ∏ r ∈ range k, (1 - a / q ^ r)

/-- Equality with the terminating hypergeometric expression, including its precise
base, argument, and sign. For `i ≤ n` the terms with `k > n-i` vanish automatically. -/
theorem P_eq_threePhiTwo {q : ℝ} (hq : 1 < q) {n j : ℕ} (hj : j ≤ n) (i : ℕ) :
    P q n i j = ∑ k ∈ range (j + 1),
      (kPoch q (q ^ j) k * kPoch q (-q ^ (n - j)) k * kPoch q (q ^ (n - i)) k) /
      (q ^ k * kPoch q (q ^ n) k * kPoch q (1 / q) k) := by
  unfold P kSeries
  refine sum_congr rfl ?_
  intro k hk
  have hq0 := (zero_lt_one.trans hq).ne'
  have hqc : q ^ k = ∏ _r ∈ range k, q := by simp
  unfold kCoef kNewton kPoch
  rw [hqc, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib,
    ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl ?_
  intro r hr
  have hlt : r < n := by
    rw [mem_range] at hk hr
    omega
  have hr₁ := sub_ne_zero.mpr (pow_lt_pow_right₀ hq hlt).ne
  have hr₂ := sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero r)).ne'
  have h (a : ℝ) (s : ℕ) : 1 - a / q ^ s = (q ^ s - a) / q ^ s := by
    rw [sub_div, div_self (pow_ne_zero s hq0)]
  rw [div_div, ← pow_succ', h, h, h, h, h]
  field_simp
  ring

private theorem newton_succ (q x : ℝ) (k : ℕ) :
    kNewton q x (k + 1) = kNewton q x k * (q ^ k - x) :=
  prod_range_succ _ _

private theorem newton_forward (q x : ℝ) (k : ℕ) :
    kNewton q (q * x) (k + 1) = q ^ k * (1 - q * x) * kNewton q x k := by
  induction k with
  | zero => simp [kNewton]
  | succ k ih =>
    rw [newton_succ _ _ (k + 1), ih, newton_succ, pow_succ]
    ring

private theorem newton_backward {q : ℝ} (hq : q ≠ 0) (x : ℝ) (k : ℕ) :
    (x - 1) * kNewton q (x / q) k = (x - q ^ k) / q ^ k * kNewton q x k := by
  induction k with
  | zero => simp [kNewton]
  | succ k ih =>
    rw [newton_succ, ← mul_assoc, ih, newton_succ, pow_succ]
    field_simp
    ring

private theorem newton_diff {q : ℝ} (hq : q ≠ 0) (Q x : ℝ) (k : ℕ) :
    (Q - x) * kNewton q (q * x) (k + 1) +
      Q * (x - 1) * kNewton q (x / q) (k + 1) =
    x * ((Q / q ^ (k + 1) - q ^ (k + 1)) * kNewton q x (k + 1) +
      (q ^ k - Q) * (q ^ (k + 1) - 1) * kNewton q x k) := by
  rw [newton_forward, mul_assoc Q, newton_backward hq, newton_succ, pow_succ]
  field_simp
  ring

private theorem coef_step {q : ℝ} (hq : 1 < q) {n j k : ℕ} (hj : j ≤ n) (hk : k < n) :
    kCoef q n j (k + 1) * ((q ^ k - q ^ n) * (q ^ (k + 1) - 1)) =
    (q ^ (n - j) - q ^ j - (q ^ n / q ^ k - q ^ k)) * kCoef q n j k := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hk₁ := sub_ne_zero.mpr (pow_lt_pow_right₀ hq hk).ne
  have hk₂ := sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero k)).ne'
  have hnj : q ^ (n - j) * q ^ j = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hj]
  unfold kCoef
  rw [prod_range_succ]
  field_simp
  rw [← hnj]
  ring

/-- The defect of the difference equation at a partial sum is just the final term
times the difference of the two diagonal entries. -/
private theorem series_defect {q : ℝ} (hq : 1 < q) {n j : ℕ} (hj : j ≤ n)
    (x : ℝ) (k : ℕ) (hk : k ≤ n) :
    (q ^ n - x) * kSeries q n j (q * x) k +
      q ^ n * (x - 1) * kSeries q n j (x / q) k -
      x * (q ^ (n - j) - q ^ j) * kSeries q n j x k =
    x * (q ^ n / q ^ k - q ^ k - (q ^ (n - j) - q ^ j)) * (kCoef q n j k * kNewton q x k) := by
  induction k with
  | zero =>
    simp [kSeries, kCoef, kNewton]
    ring
  | succ k ih =>
    have hs (y : ℝ) : kSeries q n j y (k + 1) =
        kSeries q n j y k + kCoef q n j (k + 1) * kNewton q y (k + 1) :=
      sum_range_succ _ _
    rw [hs, hs, hs]
    linear_combination
      ih (Nat.le_of_succ_le hk) +
      kCoef q n j (k + 1) * newton_diff (zero_lt_one.trans hq).ne' (q ^ n) x k +
      x * kNewton q x k * coef_step hq hj (Nat.lt_of_succ_le hk)

/-- The multiplicative difference equation, with no grid restriction on `x`. -/
theorem kSeries_diff {q : ℝ} (hq : 1 < q) {n j : ℕ} (hj : j ≤ n) (x : ℝ) :
    (q ^ n - x) * kSeries q n j (q * x) j +
      q ^ n * (x - 1) * kSeries q n j (x / q) j =
    x * (q ^ (n - j) - q ^ j) * kSeries q n j x j := by
  have hdiv : q ^ n / q ^ j = q ^ (n - j) := by
    apply (div_eq_iff (pow_ne_zero j (zero_lt_one.trans hq).ne')).2
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h := series_defect hq hj x j hj
  rw [hdiv, sub_self, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp h

/-- The normalization at the last row. -/
theorem P_last (q : ℝ) (n j : ℕ) : P q n n j = 1 := by
  simp only [P, kSeries, Nat.sub_self, pow_zero]
  rw [sum_range_succ']
  have hz (k : ℕ) : kNewton q 1 (k + 1) = 0 := by
    unfold kNewton
    rw [prod_range_succ']
    simp
  simp only [hz, mul_zero, sum_const_zero, zero_add]
  simp [kNewton, kCoef]

/-- The three-term difference equation in row order. The extra column
arguments at the two boundary rows are multiplied by zero. -/
theorem P_diff {q : ℝ} (hq : 1 < q) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (q ^ i - 1) * P q n (i - 1) j + (q ^ n - q ^ i) * P q n (i + 1) j =
      (q ^ (n - j) - q ^ j) * P q n i j := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hx : q ^ (n - i) * q ^ i = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hi]
  have h₁ : (q ^ i - 1) * P q n (i - 1) j =
      (q ^ i - 1) * kSeries q n j (q * q ^ (n - i)) j := by
    by_cases hi₀ : i = 0
    · simp [hi₀]
    · unfold P
      rw [show n - (i - 1) = n - i + 1 by omega, pow_succ']
  have h₂ : (q ^ n - q ^ i) * P q n (i + 1) j =
      (q ^ n - q ^ i) * kSeries q n j (q ^ (n - i) / q) j := by
    by_cases hin : i = n
    · simp [hin]
    · have h : q ^ (n - i) / q = q ^ (n - (i + 1)) := by
        apply (div_eq_iff hq0).2
        rw [← pow_succ, show n - (i + 1) + 1 = n - i by omega]
      rw [h, P]
  rw [h₁, h₂, P]
  apply mul_left_cancel₀ (pow_ne_zero (n - i) hq0)
  rw [mul_add, ← mul_assoc, mul_sub, hx, mul_one, ← mul_assoc _ (_ - _), mul_sub, hx,
    ← mul_assoc]
  rw [show q ^ (n - i) * q ^ n - q ^ n = q ^ n * (q ^ (n - i) - 1) by ring]
  exact kSeries_diff hq hj _

end RamifiedSiegelSeries

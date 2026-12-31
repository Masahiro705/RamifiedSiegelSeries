module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Ramified Siegel series, even block
Lean 4.37.1 · Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
The finite-dimensional theorem is independent of the analytic derivation of the kernel.
-/

set_option autoImplicit false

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

end

/-! Coefficients of the even restriction of the squared tridiagonal operator. -/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

def lower (q : ℝ) (i : ℕ) := (q^(2*i)-1)*(q^(2*i)/q-1)

def upper (q : ℝ) (N i : ℕ) := (q^(2*N)-q^(2*i))*(q^(2*N)-q^(2*i)*q)

def middle (q : ℝ) (N i : ℕ) :=
  (q^(2*i)-1)*(q^(2*N)-q^(2*i)/q)+(q^(2*N)-q^(2*i))*(q^(2*i)*q-1)

end RamifiedSiegelSeries

end

/-!
# The full and even q-Krawtchouk spectra

The two boundary coefficients vanish. We can therefore evaluate each operator on
an arbitrary extension of a finite vector to the natural numbers. This lets us
compute the two steps of the walk before restricting to even rows.

A nonzero lower diagonal makes the last coordinate a normalization for *any*
eigenvalue of the even operator. The zero eigenvalue in the middle causes no
exception, since the downward recursion never divides by the eigenvalue.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

/-- Rows numbered from zero through `n`. -/
abbrev Vec (n : ℕ) := Fin (n + 1) → ℝ

/-- Restrict a sequence to the rows of a finite vector. -/
def cut (n : ℕ) (f : ℕ → ℝ) : Vec n := fun i => f i

def coord (n k : ℕ) : Vec n →ₗ[ℝ] ℝ :=
  LinearMap.proj (⟨min k n, by omega⟩ : Fin (n + 1))

theorem exists_cut {n : ℕ} (v : Vec n) : ∃ f : ℕ → ℝ, cut n f = v := by
  refine ⟨fun i => coord n i v, ?_⟩
  funext i
  change v ⟨min i.val n, _⟩ = v i
  exact congrArg v (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

/-- The tridiagonal q-Krawtchouk operator. -/
def T (q : ℝ) (n : ℕ) : Module.End ℝ (Vec n) :=
  LinearMap.pi fun i : Fin (n + 1) =>
    (q ^ i.val - 1) • coord n (i.val - 1) + (q ^ n - q ^ i.val) • coord n (i.val + 1)

private def step (q : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (q ^ i - 1) * f (i - 1) + (q ^ n - q ^ i) * f (i + 1)

private theorem T_cut (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    T q n (cut n f) = cut n (step q n f) := by
  funext i
  change (q ^ i.val - 1) * f (min (i.val - 1) n) +
    (q ^ n - q ^ i.val) * f (min (i.val + 1) n) = step q n f i
  unfold step
  rw [min_eq_left (show i.val - 1 ≤ n by omega)]
  by_cases hi : i.val = n
  · simp [hi]
  · rw [min_eq_left (show i.val + 1 ≤ n by omega)]

theorem T_apply (q : ℝ) {n : ℕ} (f : ℕ → ℝ) (i : Fin (n + 1)) :
    T q n (cut n f) i =
      (q ^ i.val - 1) * f (i.val - 1) + (q ^ n - q ^ i.val) * f (i.val + 1) := by
  rw [T_cut]
  rfl

/-- The even block of the square, with the original rows `2*i` now numbered `i`. -/
def L (q : ℝ) (N : ℕ) : Module.End ℝ (Vec N) :=
  LinearMap.pi fun i : Fin (N + 1) =>
    lower q i • coord N (i.val - 1) + middle q N i • coord N i.val +
    upper q N i • coord N (i.val + 1)

theorem L_apply {q : ℝ} (_hq : 1 < q) {N : ℕ} (f : ℕ → ℝ) (i : Fin (N + 1)) :
    L q N (cut N f) i =
      lower q i * f (i.val - 1) + middle q N i * f i + upper q N i * f (i.val + 1) := by
  change lower q i * f (min (i.val - 1) N) + middle q N i * f (min i.val N) +
    upper q N i * f (min (i.val + 1) N) = _
  rw [min_eq_left (show i.val - 1 ≤ N by omega), min_eq_left (Nat.le_of_lt_succ i.isLt)]
  by_cases hi : i.val = N
  · simp [upper, hi]
  · rw [min_eq_left (show i.val + 1 ≤ N by omega)]

def evenPart (N : ℕ) (v : Vec (2 * N)) : Vec N :=
  fun i => v ⟨2 * i.val, by omega⟩

private theorem step_twice {q : ℝ} (hq : 1 < q) (N : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    step q (2 * N) (step q (2 * N) f) (2 * i) =
    lower q i * f (2 * (i - 1)) + middle q N i * f (2 * i) +
    upper q N i * f (2 * (i + 1)) := by
  unfold step lower middle upper
  by_cases hi : i = 0
  · subst i
    simp
    ring
  have hpow : q ^ (2 * i - 1) = q ^ (2 * i) / q := by
    rw [eq_div_iff (show q ≠ 0 from ne_of_gt (lt_trans zero_lt_one hq)),
      ← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 * i by omega)]
  rw [hpow, pow_succ, show 2 * i - 1 - 1 = 2 * (i - 1) by omega,
    show 2 * i - 1 + 1 = 2 * i by omega, show 2 * i + 1 - 1 = 2 * i by omega,
    show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
  ring

/-- Restriction to even coordinates intertwines `T²` with `L`. -/
theorem L_square {q : ℝ} (hq : 1 < q) (N : ℕ) (v : Vec (2 * N)) :
    L q N (evenPart N v) = evenPart N ((T q (2 * N) ^ 2) v) := by
  obtain ⟨f, rfl⟩ := exists_cut v
  rw [sq, mul_apply_eq_comp, T_cut, T_cut]
  funext i
  change L q N (cut N (fun k => f (2 * k))) i = _
  rw [L_apply hq]
  exact (step_twice hq N f i).symm

/-- A column of the complete q-Krawtchouk matrix. -/
def fullCol (q : ℝ) (n j : ℕ) : Vec n := cut n fun i => P q n i j

@[simp] theorem fullCol_last (q : ℝ) (n j : ℕ) : fullCol q n j (Fin.last n) = 1 :=
  P_last q n j

theorem T_fullCol {q : ℝ} (hq : 1 < q) {n j : ℕ} (hj : j ≤ n) :
    T q n (fullCol q n j) = (q ^ (n - j) - q ^ j) • fullCol q n j := by
  funext i
  unfold fullCol
  rw [T_apply]
  exact P_diff hq (Nat.le_of_lt_succ i.isLt) hj

/-- An even-row column, defined for the whole original column range `0 ≤ j ≤ 2*N`. -/
def evenCol (q : ℝ) (N j : ℕ) : Vec N := cut N fun i => P q (2 * N) (2 * i) j

@[simp] theorem evenCol_last (q : ℝ) (N j : ℕ) : evenCol q N j (Fin.last N) = 1 :=
  P_last q (2 * N) j

theorem L_evenCol {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2 * N) :
    L q N (evenCol q N j) = ((q ^ (2 * N - j) - q ^ j) ^ 2) • evenCol q N j := by
  change L q N (evenPart N (fullCol q (2 * N) j)) = _
  rw [L_square hq, sq, mul_apply_eq_comp, T_fullCol hq hj, map_smul, T_fullCol hq hj,
    smul_smul, sq]
  rfl

/-- The unsquared spectrum is simple in every degree. -/
theorem full_strictAnti {q : ℝ} (hq : 1 < q) (n : ℕ) :
    StrictAnti (fun j : Fin (n + 1) => q ^ (n - j.val) - q ^ j.val) := by
  intro i j hij
  have h : i.val < j.val := hij
  exact sub_lt_sub (pow_lt_pow_right₀ hq (show n - j.val < n - i.val by omega))
    (pow_lt_pow_right₀ hq h)

/-- Retaining columns `0..N` removes the multiplicities caused by squaring. -/
theorem even_strictAnti {q : ℝ} (hq : 1 < q) (N : ℕ) :
    StrictAnti (fun j : Fin (N + 1) => (q ^ (2 * N - j.val) - q ^ j.val) ^ 2) := by
  intro i j hij
  have h : i.val < j.val := hij
  have hn (k : Fin (N + 1)) : 0 ≤ q ^ (2 * N - k.val) - q ^ k.val :=
    sub_nonneg.mpr (pow_le_pow_right₀ hq.le (by omega))
  exact (sq_lt_sq₀ (hn j) (hn i)).mpr
    (sub_lt_sub
      (pow_lt_pow_right₀ hq (show 2 * N - j.val < 2 * N - i.val by omega))
      (pow_lt_pow_right₀ hq h))

theorem fullCol_independent {q : ℝ} (hq : 1 < q) (n : ℕ) :
    LinearIndependent ℝ (fun j : Fin (n + 1) => fullCol q n j) := by
  apply (T q n).eigenvectors_linearIndependent' _ (full_strictAnti hq n).injective
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr (T_fullCol hq (Nat.le_of_lt_succ j.isLt)), ?_⟩
  intro h
  simpa using congrFun h (Fin.last n)

theorem evenCol_independent {q : ℝ} (hq : 1 < q) (N : ℕ) :
    LinearIndependent ℝ (fun j : Fin (N + 1) => evenCol q N j) := by
  apply (L q N).eigenvectors_linearIndependent' _ (even_strictAnti hq N).injective
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr (L_evenCol hq (show j.val ≤ 2 * N by omega)), ?_⟩
  intro h
  simpa using congrFun h (Fin.last N)

/-- The full spectral basis, without a parity assumption on `n`. -/
def fullBasis {q : ℝ} (hq : 1 < q) (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (Vec n) :=
  basisOfLinearIndependentOfCardEqFinrank (fullCol_independent hq n)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

@[simp] theorem fullBasis_apply {q : ℝ} (hq : 1 < q) (n : ℕ) (j : Fin (n + 1)) :
    fullBasis hq n j = fullCol q n j := by
  simp [fullBasis]

/-- The even spectral basis, including the zero mode at `j = N`. -/
def evenBasis {q : ℝ} (hq : 1 < q) (N : ℕ) : Module.Basis (Fin (N + 1)) ℝ (Vec N) :=
  basisOfLinearIndependentOfCardEqFinrank (evenCol_independent hq N)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

@[simp] theorem evenBasis_apply {q : ℝ} (hq : 1 < q) (N : ℕ) (j : Fin (N + 1)) :
    evenBasis hq N j = evenCol q N j := by
  simp [evenBasis]

theorem lower_pos {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 0 < i) : 0 < lower q i :=
  mul_pos (sub_pos.mpr (one_lt_pow₀ hq (by omega)))
    (sub_pos.mpr ((one_lt_div (lt_trans zero_lt_one hq)).mpr
      (by simpa using pow_lt_pow_right₀ hq (show 1 < 2 * i by omega))))

/-- Downward uniqueness. This is independent of the spectral formula and needs
only the nonvanishing lower diagonal. -/
theorem L_unique {q : ℝ} (hq : 1 < q) {N : ℕ} {μ : ℝ} {v w : Vec N}
    (hv : L q N v = μ • v) (hw : L q N w = μ • w)
    (hlast : v (Fin.last N) = w (Fin.last N)) : v = w := by
  obtain ⟨f, rfl⟩ := exists_cut v
  obtain ⟨g, rfl⟩ := exists_cut w
  change f N = g N at hlast
  suffices hd : ∀ i, i ≤ N → ∀ k, i ≤ k → k ≤ N → f k = g k by
    funext i
    exact hd 0 (Nat.zero_le N) i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro k hk hk'
    rwa [le_antisymm hk' hk]
  | of_succ i hi ih =>
    intro k hk hk'
    by_cases he : i = k
    · subst k
      let t : Fin (N + 1) := ⟨i + 1, by omega⟩
      have hf := congrFun hv t
      have hg := congrFun hw t
      rw [L_apply hq] at hf hg
      change lower q (i+1) * f i + middle q N (i+1) * f (i+1) +
        upper q N (i+1) * f (i+2) = μ * f (i+1) at hf
      change lower q (i+1) * g i + middle q N (i+1) * g (i+1) +
        upper q N (i+1) * g (i+2) = μ * g (i+1) at hg
      have hu : upper q N (i+1) * f (i+2) = upper q N (i+1) * g (i+2) := by
        by_cases ht : i + 1 = N
        · simp [upper, ht]
        · rw [ih (i+2) (by omega) (by omega)]
      rw [ih (i+1) le_rfl (by omega), hu, ← hg] at hf
      exact mul_left_cancel₀ (lower_pos hq (Nat.succ_pos i)).ne'
        (add_right_cancel (add_right_cancel hf))
    · exact ih k (by omega) hk'

theorem evenCol_reflect {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2 * N) :
    evenCol q N (2 * N - j) = evenCol q N j := by
  have h := L_evenCol hq (Nat.sub_le (2 * N) j)
  rw [Nat.sub_sub_self hj, ← neg_sub (q ^ (2 * N - j)) (q ^ j), neg_sq] at h
  exact L_unique hq h (L_evenCol hq hj) (by simp)

/-- The last row determines the eigenvalue of any commuting operator. -/
theorem diagonal_of_commute {q : ℝ} (hq : 1 < q) {N : ℕ} (A : Module.End ℝ (Vec N))
    (hc : Commute (L q N) A) {j : ℕ} (hj : j ≤ 2 * N) :
    A (evenCol q N j) = A (evenCol q N j) (Fin.last N) • evenCol q N j := by
  apply L_unique hq (μ := (q ^ (2 * N - j) - q ^ j) ^ 2)
  · rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, L_evenCol hq hj, map_smul]
  · rw [map_smul, L_evenCol hq hj, smul_comm]
  · simp

/-- A matrix in the commutant is determined by its last row. -/
theorem eq_of_commute_of_last {q : ℝ} (hq : 1 < q) {N : ℕ} {A B : Module.End ℝ (Vec N)}
    (ha : Commute (L q N) A) (hb : Commute (L q N) B)
    (hlast : ∀ v, A v (Fin.last N) = B v (Fin.last N)) : A = B := by
  apply (evenBasis hq N).ext
  intro j
  have hj : j.val ≤ 2 * N := by omega
  rw [evenBasis_apply, diagonal_of_commute hq A ha hj, hlast, ← diagonal_of_commute hq B hb hj]

/-- The first coordinate cannot vanish. The forward recursion would then force
all entries, including the normalized last one, to vanish. -/
theorem P_zero_ne {q : ℝ} (hq : 1 < q) {n j : ℕ} (hj : j ≤ n) : P q n 0 j ≠ 0 := by
  intro h
  have hz (i : ℕ) (hi : i ≤ n) : P q n i j = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact h
      | succ i =>
        have he := P_diff hq (show i ≤ n by omega) hj
        rw [ih i (by omega) (by omega), ih (i-1) (by omega) (by omega),
          mul_zero, zero_add, mul_zero] at he
        exact (mul_eq_zero.mp he).resolve_left (sub_pos.mpr (pow_lt_pow_right₀ hq hi)).ne'
  exact one_ne_zero ((P_last q n j).symm.trans (hz n le_rfl))

theorem evenCol_zero_ne {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2 * N) :
    evenCol q N j 0 ≠ 0 := P_zero_ne hq hj

end RamifiedSiegelSeries

end

/-!
# The eigenbases over the complex numbers

The scalar `β` restores the row factors removed from the difference equation.
We first cancel those factors from a putative linear relation. Its real and
imaginary parts are real linear relations, both trivial by the real basis theorem.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

private theorem complex_independent {n : ℕ} {v : Fin (n + 1) → Vec n}
    (hv : LinearIndependent ℝ v) (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) :
    LinearIndependent ℂ (fun j i => d i * (v j i : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro a ha j
  have h (i : Fin (n + 1)) : ∑ k, a k * (v k i : ℂ) = 0 := by
    apply mul_left_cancel₀ (hd i)
    rw [mul_zero, mul_sum]
    have hi := congrArg (LinearMap.proj i : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) ha
    rw [map_sum, map_zero] at hi
    simpa only [map_smul, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm (d i)]
      using hi
  apply Complex.ext
  · refine hv (fun k => (a k).re) ?_ j
    funext i
    have hr := congrArg Complex.reAddGroupHom (h i)
    rw [map_sum, map_zero] at hr
    simpa [sum_apply, Complex.mul_re] using hr
  · refine hv (fun k => (a k).im) ?_ j
    funext i
    have hi := congrArg Complex.imAddGroupHom (h i)
    rw [map_sum, map_zero] at hi
    simpa [sum_apply, Complex.mul_im] using hi

/-- Complete column with the original row factor. -/
def cFullCol (q : ℝ) (β : ℂ) (n j : ℕ) (i : Fin (n + 1)) : ℂ :=
  β ^ i.val * (fullCol q n j i : ℂ)

/-- Restriction of the complex column to the even rows. -/
def cEvenCol (q : ℝ) (β : ℂ) (N j : ℕ) (i : Fin (N + 1)) : ℂ :=
  β ^ (2 * i.val) * (evenCol q N j i : ℂ)

theorem cFullCol_independent {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin (n + 1) => cFullCol q β n j) :=
  complex_independent (fullCol_independent hq n) (fun i => β ^ i.val)
    (fun _ => pow_ne_zero _ hβ)

theorem cEvenCol_independent {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (N : ℕ) :
    LinearIndependent ℂ (fun j : Fin (N + 1) => cEvenCol q β N j) :=
  complex_independent (evenCol_independent hq N) (fun i => β ^ (2 * i.val))
    (fun _ => pow_ne_zero _ hβ)

/-- Full complex basis for any nonzero row parameter. -/
def cFullBasis {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (cFullCol_independent hq hβ n)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp] theorem cFullBasis_apply {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0)
    (n : ℕ) (j : Fin (n + 1)) : cFullBasis hq hβ n j = cFullCol q β n j := by
  simp [cFullBasis]

/-- The first `N + 1` columns form a basis on the even rows. -/
def cEvenBasis {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (N : ℕ) :
    Module.Basis (Fin (N + 1)) ℂ (Fin (N + 1) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (cEvenCol_independent hq hβ N)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp] theorem cEvenBasis_apply {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0)
    (N : ℕ) (j : Fin (N + 1)) : cEvenBasis hq hβ N j = cEvenCol q β N j := by
  simp [cEvenBasis]

end RamifiedSiegelSeries

end

/-! # The terminating balanced kernel
The symmetric kernel is obtained by removing the reversible measure from the
columns of the even intertwining matrix. Its two spatial indices are half the
original indices. The parameter in the shifted factorials is `b = q⁻²`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

def poch (b z : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, (1 - z * b ^ k)
def grid (q : ℝ) (i : ℕ) : ℝ := (q ^ 2) ^ i
def base (q : ℝ) : ℝ := (q ^ 2)⁻¹
def Generic (q u : ℝ) : Prop := ∀ i j : ℕ, u * grid q i ≠ grid q j

/-- Part independent of the two indices in the terminating series. -/
def hypCoeff (q u : ℝ) (N k : ℕ) : ℝ :=
  base q ^ k * poch (base q) (u*q*grid q N) k * poch (base q) (u*q) k /
    (poch (base q) (grid q N) k * poch (base q) (base q) k)

/-- One term of the symmetric kernel, including the prefactor. -/
def hyp (q u : ℝ) (N i j k : ℕ) : ℝ :=
  base q ^ (i*j) *
    (poch (base q) (u*grid q j) i * poch (base q) (u*grid q i) j) /
    (poch (base q) (grid q N/q) i * poch (base q) (grid q N/q) j) *
    hypCoeff q u N k *
    (poch (base q) (grid q i) k * poch (base q) (grid q j) k) /
    (poch (base q) (u*grid q i) k * poch (base q) (u*grid q j) k)

/-- Symmetric kernel, before continuation across removable singularities. -/
def G (q u : ℝ) (N i j : ℕ) : ℝ :=
  ∑ k ∈ range (N+1), hyp q u N i j k

theorem hyp_symm (q u : ℝ) (N i j k : ℕ) : hyp q u N i j k = hyp q u N j i k := by
  unfold hyp
  rw [Nat.mul_comm i j]
  ring

theorem G_symm (q u : ℝ) (N i j : ℕ) : G q u N i j = G q u N j i := by
  exact sum_congr rfl fun k _ ↦ hyp_symm q u N i j k

@[simp] theorem poch_zero (b x : ℝ) : poch b x 0 = 1 := by simp [poch]

theorem poch_succ (b x : ℝ) (k : ℕ) :
    poch b x (k+1) = poch b x k * (1 - x * b ^ k) := prod_range_succ _ k

theorem G_zero_col (q u : ℝ) (N i : ℕ) :
    G q u N i 0 = poch (base q) u i / poch (base q) (grid q N / q) i := by
  unfold G
  rw [sum_eq_single 0]
  · simp [hyp, hypCoeff, grid]
  · intro k _ hk
    have hz : poch (base q) (grid q 0) k = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp [grid])
    simp [hyp, hz]
  · simp

end RamifiedSiegelSeries

end

/-!
# Shifting the spectral parameter

The first row of the kernel, with its measure removed, is a product.
Its shift in the parameter by a factor of q² can be expressed using L.
The proof never divides by a factor depending on u. It therefore applies
also to u = 1, q², ... where the original sum has removable singularities.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset

def edge (q u : ℝ) (N i : ℕ) : ℝ :=
  poch (base q) u i / poch (base q) (grid q N / q) i

theorem odd_gap {q : ℝ} (hq : 1 < q) (N i : ℕ) : q ^ (2*N) ≠ q * q ^ (2*i) := by
  rw [← pow_succ']
  exact fun h => by have := (pow_right_strictMono₀ hq).injective h; omega

private theorem edge_succ {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    edge q u N (i+1) = q * (u - q^(2*i)) / (q^(2*N) - q * q^(2*i)) * edge q u N i := by
  have hq0 := (zero_lt_one.trans hq).ne'
  unfold edge
  rw [poch_succ, poch_succ, mul_div_mul_comm, mul_comm]
  congr 1
  simp only [base, grid, inv_pow, ← pow_mul]
  field_simp
  rw [← neg_sub, ← neg_sub _ (q^(2*N)), neg_div, div_neg]

private theorem edge_shift_succ {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    edge q (q^2*u) N (i+1) =
      q * q^(2*i) * (q^2*u - 1) / (q^(2*N) - q * q^(2*i)) * edge q u N i := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hp : poch (base q) (q^2*u) (i+1) = poch (base q) u i * (1-q^2*u) := by
    unfold poch
    rw [prod_range_succ']
    simp only [pow_zero, mul_one]
    congr 1
    apply prod_congr rfl
    intro r _
    rw [pow_succ _ r]
    unfold base
    field_simp
  unfold edge
  rw [hp, poch_succ, mul_div_mul_comm, mul_comm]
  congr 1
  simp only [base, grid, inv_pow, ← pow_mul]
  field_simp
  rw [← neg_sub, ← neg_sub _ (q^(2*N)), neg_div, div_neg]

private theorem edge_up {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    upper q N i * edge q u N (i+1) =
      (q^(2*N)-q^(2*i))*q*(u-q^(2*i)) * edge q u N i := by
  have h := sub_ne_zero.mpr (odd_gap hq N i)
  rw [edge_succ hq]
  unfold upper
  rw [mul_comm (q^(2*i)) q]
  rw [mul_comm q (q^(2*i))] at h ⊢
  field_simp

private theorem algebra_step (q a x u t : ℝ) (hq : q ≠ 0) (ha : a ≠ 0) (hx : a ≠ q*x) :
    let y := x*q^2
    let w := q*(u-x)/(a-q*x)*t
    (1-q*u)*(1-q*u/a)*(q*x*(q^2*u-1)/(a-q*x)*t) =
      (1-q*u)^2*w - q*u/a * ((y-1)*(y/q-1)*t +
        ((y-1)*(a-y/q)+(a-y)*(y*q-1))*w + (a-y)*q*(u-y)*w) := by
  dsimp only
  have h := sub_ne_zero.mpr hx
  field_simp
  ring

/-- The q²-translation formula on a vector of shifted factorials. -/
theorem edge_shift {q : ℝ} (hq : 1 < q) (u : ℝ) (N : ℕ) :
    ((1-q*u)*(1-q*u/q^(2*N))) • cut N (edge q (q^2*u) N) =
      (1-q*u)^2 • cut N (edge q u N) - (q*u/q^(2*N)) • L q N (cut N (edge q u N)) := by
  have hq0 := (zero_lt_one.trans hq).ne'
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L_apply hq]
  unfold cut
  rw [edge_up hq]
  unfold lower middle
  obtain ⟨_ | i, hi⟩ := i
  · simp [edge]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel, edge_shift_succ hq, edge_succ hq,
      Nat.mul_add, Nat.mul_one, pow_add]
    exact algebra_step q (q^(2*N)) (q^(2*i)) u (edge q u N i) hq0
      (pow_ne_zero _ hq0) (odd_gap hq N i)

theorem edge_one (q : ℝ) (N i : ℕ) : edge q 1 N i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [edge]
  | succ i =>
    have h : poch (base q) 1 (i+1) = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.succ_pos i)) (by simp)
    simp [edge, h]

end RamifiedSiegelSeries

end

/-!
# Detailed balance on the even rows

The reversible measure normalized at row zero is exactly the column factor
removed from the intertwining kernel. The discrete Green identity follows
by summing the difference of consecutive edge terms. Both end terms vanish.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

/-- The reversible weight with value one at the first row. -/
def weight (q : ℝ) (N i : ℕ) : ℝ :=
  (base q) ^ i * poch (base q) (grid q N) i * poch (base q) (grid q N / q) i /
    (poch (base q) (1 / q) i * poch (base q) (base q) i)

@[simp] theorem weight_zero (q : ℝ) (N : ℕ) : weight q N 0 = 1 := by
  simp [weight]

private theorem weight_step (q : ℝ) (N i : ℕ) :
    weight q N (i + 1) = weight q N i *
    (base q * (1 - grid q N * base q ^ i) * (1 - grid q N / q * base q ^ i) /
      ((1 - 1 / q * base q ^ i) * (1 - base q * base q ^ i))) := by
  unfold weight
  simp only [pow_succ, poch_succ, div_mul_div_comm]
  congr 1 <;> ring

private theorem balance_ratio {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ x) (y : ℝ) :
    ((q ^ 2)⁻¹ * (1 - y * x⁻¹) * (1 - y / q * x⁻¹) /
      ((1 - 1 / q * x⁻¹) * (1 - (q ^ 2)⁻¹ * x⁻¹))) *
      ((x * q ^ 2 - 1) * (x * q ^ 2 / q - 1)) = (y - x) * (y - x * q) := by
  have hq0 := zero_lt_one.trans hq
  have hx0 := zero_lt_one.trans_le hx
  have ha : 0 < 1 - 1 / q * x⁻¹ :=
    sub_pos.mpr ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)).trans_lt
      (div_lt_self zero_lt_one hq))
  have hb : 0 < 1 - (q ^ 2)⁻¹ * x⁻¹ :=
    sub_pos.mpr ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)).trans_lt
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by decide))))
  rw [div_mul_eq_mul_div, div_eq_iff (mul_pos ha hb).ne']
  field_simp
  ring

/-- Detailed balance holds also at the upper endpoint, where both sides vanish. -/
theorem detailed_balance {q : ℝ} (hq : 1 < q) (N i : ℕ) :
    weight q N (i + 1) * lower q (i + 1) = weight q N i * upper q N i := by
  rw [weight_step, mul_assoc]
  apply congrArg (fun x => weight q N i * x)
  unfold base lower upper
  rw [inv_pow, Nat.mul_add, Nat.mul_one, pow_add]
  simpa only [grid, ← pow_mul] using
    (balance_ratio hq (one_le_pow₀ hq.le (n := 2 * i)) (q ^ (2 * N)))

theorem upper_pos {q : ℝ} (hq : 1 < q) {N i : ℕ} (hi : i < N) : 0 < upper q N i := by
  unfold upper
  rw [← pow_succ]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_right₀ hq (by omega)))
    (sub_pos.mpr (pow_lt_pow_right₀ hq (by omega)))

theorem weight_pos {q : ℝ} (hq : 1 < q) {N i : ℕ} (hi : i ≤ N) : 0 < weight q N i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := mul_pos (ih (by omega)) (upper_pos hq (show i < N by omega))
    rw [← detailed_balance hq] at h
    exact pos_of_mul_pos_left h (lower_pos hq (Nat.succ_pos i)).le

/-- Weighted bilinear form on even rows. -/
def pairing (q : ℝ) (N : ℕ) : Vec N →ₗ[ℝ] Vec N →ₗ[ℝ] ℝ :=
  ∑ i : Fin (N + 1), weight q N i •
    (LinearMap.proj i : Vec N →ₗ[ℝ] ℝ).smulRight (LinearMap.proj i : Vec N →ₗ[ℝ] ℝ)

theorem pairing_apply (q : ℝ) (N : ℕ) (v w : Vec N) :
    pairing q N v w = ∑ i : Fin (N + 1), weight q N i * v i * w i := by
  simp only [pairing, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, smul_eq_mul, mul_assoc]

theorem pairing_symm (q : ℝ) (N : ℕ) (v w : Vec N) :
    pairing q N v w = pairing q N w v := by
  rw [pairing_apply, pairing_apply]
  exact sum_congr rfl fun i _ => mul_right_comm ..

theorem pairing_L {q : ℝ} (hq : 1 < q) (N : ℕ) (v w : Vec N) :
    pairing q N (L q N v) w = pairing q N v (L q N w) := by
  obtain ⟨f, rfl⟩ := exists_cut v
  obtain ⟨g, rfl⟩ := exists_cut w
  let edge (i : ℕ) :=
    weight q N i * lower q i * (f i * g (i - 1) - f (i - 1) * g i)
  rw [pairing_apply, pairing_apply, ← sub_eq_zero, ← sum_sub_distrib]
  trans ∑ i : Fin (N + 1), (edge (i.val + 1) - edge i.val)
  · apply sum_congr rfl
    intro i _
    rw [L_apply hq, L_apply hq]
    simp only [edge, cut, Nat.add_sub_cancel, detailed_balance hq]
    ring
  · rw [Fin.sum_univ_eq_sum_range (fun i => edge (i+1) - edge i), sum_range_sub]
    simp only [edge, detailed_balance hq]
    simp [lower, upper]

end RamifiedSiegelSeries

end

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

end

/-!
# Endpoints and the spectral shift

Every operator commuting with L acts by a scalar on each of its eigenlines.
Since the columns are normalized at N, the scalar is exactly the value in
the last row. To evaluate that row we transport the shift of the opposite
endpoint along each line and interpolate on the infinite grid q^(2m).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Polynomial

def spectralPoly (q : ℝ) (N j : ℕ) : ℝ[X] :=
  ∏ k ∈ range N, (if k < N-j then C (q^(2*k+1))*X - 1 else C (q^(2*k+1))-X) *
    C (q^(2*k+1)-1)⁻¹

@[simp] theorem spectralPoly_eval (q u : ℝ) (N j : ℕ) :
    eval u (spectralPoly q N j) = spectral q u N j := by
  unfold spectralPoly spectral
  rw [eval_prod]
  refine prod_congr rfl fun k _ => ?_
  split <;> simp [div_eq_mul_inv]

/-- The first row fixes the last-row value of a commuting operator.
Both endpoints are used here. The nonvanishing needed for cancellation
is a consequence of the difference equation. -/
theorem endpoint_transfer {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2*N)
    (A : Module.End ℝ (Vec N)) (ha : Commute (L q N) A) :
    A (evenCol q N j) (Fin.last N) * evenCol q N j 0 = A (evenCol q N j) 0 :=
  (congrFun (diagonal_of_commute hq A ha hj) 0).symm

private theorem edge_pair_one (q : ℝ) (N : ℕ) (v : Vec N) :
    pairing q N (cut N (edge q 1 N)) v = v 0 := by
  rw [pairing_apply, sum_eq_single 0]
  · simp [cut, edge_one]
  · intro i _ hi
    have h : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [cut, edge_one, h]
  · simp

/-- Translation of the first row against an eigenvector. -/
theorem edge_pair_shift {q : ℝ} (hq : 1 < q) (u : ℝ) {N j : ℕ} (hj : j ≤ 2*N) :
    (1-q*u)*(1-q*u/q^(2*N)) * pairing q N (cut N (edge q (q^2*u) N)) (evenCol q N j) =
      ((1-q*u)^2-q*u/q^(2*N)*(q^(2*N-j)-q^j)^2) *
        pairing q N (cut N (edge q u N)) (evenCol q N j) := by
  have h := congrArg (fun v => pairing q N v (evenCol q N j)) (edge_shift hq u N)
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    pairing_L hq, L_evenCol hq hj] at h
  rw [h]
  ring

private theorem no_grid_pole {q : ℝ} (hq : 1 < q) (N m : ℕ) :
    (1-q*grid q m)*(1-q*grid q m/q^(2*N)) ≠ 0 := by
  unfold grid
  rw [← pow_mul]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
  · rw [← pow_succ']
    exact (one_lt_pow₀ hq (Nat.succ_ne_zero _)).ne
  · intro he
    exact odd_gap hq N m (by
      have hh := (div_eq_iff (pow_ne_zero (2*N) (zero_lt_one.trans hq).ne')).mp he.symm
      simpa using hh.symm)

/-- Last-row evaluation for any polynomial family with the indicated
commutation and first-row identities. Only these two inputs depend on
the particular hypergeometric kernel. -/
theorem endpoint_evaluation {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ N)
    (A : ℝ → Module.End ℝ (Vec N))
    (hc : ∀ u, Commute (L q N) (A u))
    (hf : ∀ u v, A u v 0 = pairing q N (cut N (edge q u N)) v)
    (p : ℝ[X]) (hp : ∀ u, eval u p = A u (evenCol q N j) (Fin.last N)) :
    p = spectralPoly q N j := by
  have hj' : j ≤ 2*N := by omega
  have eq (u : ℝ) : eval u p * evenCol q N j 0 =
      pairing q N (cut N (edge q u N)) (evenCol q N j) := by
    rw [hp, endpoint_transfer hq hj' _ (hc u), hf]
  have shift (u : ℝ) :
      (1-q*u)*(1-q*u/q^(2*N)) * eval (q^2*u) p =
        ((1-q*u)^2-q*u/q^(2*N)*(q^(2*N-j)-q^j)^2) * eval u p := by
    apply mul_right_cancel₀ (evenCol_zero_ne hq hj')
    rw [mul_assoc, eq, mul_assoc _ (eval u p), eq, edge_pair_shift hq u hj']
  apply eq_of_infinite_eval_eq
  have hinj : Function.Injective (grid q) :=
    (pow_right_strictMono₀ (one_lt_pow₀ hq (by decide : 2 ≠ 0))).injective
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  change eval (grid q m) p = eval (grid q m) (spectralPoly q N j)
  rw [spectralPoly_eval]
  induction m with
  | zero =>
    rw [show grid q 0 = 1 by simp [grid], spectral_one hq]
    apply mul_right_cancel₀ (evenCol_zero_ne hq hj')
    rw [eq, one_mul, edge_pair_one]
  | succ m ih =>
    rw [show grid q (m+1) = q^2 * grid q m by simp only [grid, pow_succ']]
    apply mul_left_cancel₀ (no_grid_pole hq N m)
    rw [shift, spectral_shift hq _ hj, ih]

end RamifiedSiegelSeries

end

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

end

/-!
# Polynomial continuation of the terminating kernel

Cancel the two shifted factorials involving the parameter **before**
specializing it. This defines the kernel over the entire parameter line,
including the points at which the terminating series has removable poles.
All inverses in the coefficients below are scalars, independent of `X`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset Polynomial

/-- The tail of a shifted factorial in the polynomial variable. -/
def pochPoly (b y : ℝ) (k i : ℕ) : Polynomial ℝ :=
  ∏ r ∈ Ico k i, (1 - X * C (y * b ^ r))

theorem pochPoly_eval (u b y : ℝ) (k i : ℕ) :
    eval u (pochPoly b y k i) = ∏ r ∈ Ico k i, (1 - u * y * b ^ r) := by
  simp only [pochPoly, eval_prod, eval_sub, eval_one, eval_mul, eval_X, eval_C, mul_assoc]

@[simp] theorem pochPoly_eval_zero (u b y : ℝ) (i : ℕ) :
    eval u (pochPoly b y 0 i) = poch b (u * y) i := by
  rw [pochPoly_eval, Nat.Ico_zero_eq_range, poch]

theorem pochPoly_cancel (u b y : ℝ) {k i : ℕ} (hi : k ≤ i) :
    poch b (u * y) k * eval u (pochPoly b y k i) = poch b (u * y) i := by
  rw [pochPoly_eval]
  exact prod_range_mul_prod_Ico _ hi

/-- A summand after cancellation. The cutoff expresses the termination from
the two upper parameters indexed by `i` and `j`. -/
def hypPoly (q : ℝ) (N i j k : ℕ) : Polynomial ℝ :=
  if k ≤ i ∧ k ≤ j then
    C (base q ^ (i * j) /
      (poch (base q) (grid q N / q) i * poch (base q) (grid q N / q) j) *
      (base q ^ k / (poch (base q) (grid q N) k * poch (base q) (base q) k)) *
      (poch (base q) (grid q i) k * poch (base q) (grid q j) k)) *
      pochPoly (base q) (q * grid q N) 0 k * pochPoly (base q) q 0 k *
      pochPoly (base q) (grid q j) k i * pochPoly (base q) (grid q i) k j
  else 0

theorem hypPoly_eval {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (N i j k : ℕ) :
    eval u (hypPoly q N i j k) = hyp q u N i j k := by
  have hne (r : ℕ) : poch (base q) (u * grid q r) k ≠ 0 :=
    prod_ne_zero_iff.mpr fun t _ => Kernel.safe hq hu r t
  unfold hypPoly
  split
  · rename_i h
    simp only [eval_mul, eval_C, pochPoly_eval_zero]
    unfold hyp hypCoeff
    rw [eq_div_iff (mul_ne_zero (hne i) (hne j)),
      ← pochPoly_cancel u (base q) (grid q j) h.1,
      ← pochPoly_cancel u (base q) (grid q i) h.2,
      ← mul_assoc u q (grid q N)]
    simp only [div_eq_mul_inv]
    ring
  · rename_i h
    rw [eval_zero]
    by_cases hi : i < k
    · exact (Kernel.hyp_zero hq N j hi).symm
    · rw [hyp_symm]
      exact (Kernel.hyp_zero hq N i (show j < k by omega)).symm

/-- Polynomial continuation of the symmetric kernel. -/
def kernelPoly (q : ℝ) (N i j : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (N + 1), hypPoly q N i j k

theorem kernelPoly_eval {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (N i j : ℕ) :
    eval u (kernelPoly q N i j) = G q u N i j := by
  rw [kernelPoly, eval_finsetSum, G]
  exact sum_congr rfl fun k _ => hypPoly_eval hq hu N i j k

/-- The negative grid is infinite and avoids all exceptional parameters. -/
theorem eq_of_generic {q : ℝ} (hq : 1 < q) {p r : Polynomial ℝ}
    (h : ∀ u, Generic q u → eval u p = eval u r) : p = r := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun i => -grid q i) := by
    intro i j hij
    exact (show StrictMono (grid q) from fun _ _ h' => Kernel.grid_lt hq h').injective
      (neg_injective hij)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨i, rfl⟩
  apply h
  intro m n
  exact ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Kernel.grid_pos hq i))
    (Kernel.grid_pos hq m)).trans (Kernel.grid_pos hq n)).ne

theorem kernelPoly_symm {q : ℝ} (hq : 1 < q) (N i j : ℕ) :
    kernelPoly q N i j = kernelPoly q N j i := by
  apply eq_of_generic hq
  intro u hu
  rw [kernelPoly_eval hq hu, kernelPoly_eval hq hu, G_symm]

theorem kernelPoly_zero_col {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    eval u (kernelPoly q N i 0) = poch (base q) u i / poch (base q) (grid q N / q) i := by
  have he : kernelPoly q N i 0 =
      pochPoly (base q) 1 0 i * C (poch (base q) (grid q N / q) i)⁻¹ := by
    apply eq_of_generic hq
    intro t ht
    rw [kernelPoly_eval hq ht, G_zero_col, eval_mul, eval_C, pochPoly_eval_zero, mul_one,
      div_eq_mul_inv]
  rw [he, eval_mul, eval_C, pochPoly_eval_zero, mul_one]
  simp only [div_eq_mul_inv]

end RamifiedSiegelSeries

end

/-! # Spatial and summation shifts of the balanced series -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Kernel

open Finset

variable {q u : ℝ} {i j N k : ℕ}

private lemma up_scalar {x y w t h l m r s p e H g d f f' v : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : x-w ≠ 0) (hb : h-y ≠ 0)
    (hh : 1-h ≠ 0) (hp : (1-l)*f' = (1-t)*f) :
    (x-w) * (1-l) *
        (p*y⁻¹ * (e*(1-v*x⁻¹)*((1-h)/(1-h*y⁻¹)*r)) /
          (s*(1-w*x⁻¹)*m) * H * (f'*g) / ((1-h)/(1-d)*u)) =
      (t-1) * (1-d) * ((x-v)/(h-y)) * (p * (e*r) / (s*m) * H * (f*g) / u) := by
  have hr : (x-w) * y⁻¹ * (1-v*x⁻¹) * ((1-h)/(1-h*y⁻¹)) * (1-w*x⁻¹)⁻¹ *
      ((1-h)/(1-d))⁻¹ = -(1-d)*((x-v)/(h-y)) := by
    rw [show 1-h*y⁻¹ = -(h-y)/y by field_simp; ring,
      show 1-w*x⁻¹ = (x-w)/x by field_simp, inv_div]
    field_simp
  calc
    _ = ((x-w) * y⁻¹ * (1-v*x⁻¹) * ((1-h)/(1-h*y⁻¹)) * (1-w*x⁻¹)⁻¹ *
          ((1-h)/(1-d))⁻¹) * ((1-l)*f') * (p * (e*r) / (s*m) * H * g / u) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
    _ = _ := by rw [hr, hp]; ring

lemma hyp_up (hq : 1 < q) (hu : Generic q u) (N i j k : ℕ) :
    (grid q i-grid q N/q) * (1-q^2*grid q i*base q^k) * hyp q u N (i+1) j k =
    (q^2*grid q i-1) * (1-q^2*u*grid q i*base q^k) * B q u (grid q i) (grid q j) *
      hyp q u N i j k := by
  have hs := x_shift hq i k
  have hu0 : 1 - q^2*u*grid q i ≠ 0 := by simpa using safe_up hq hu i 0
  unfold hyp B
  rw [u_shift hq hu i j, u_shift hq hu i k, poch_succ, poch_succ, add_mul, one_mul,
    pow_add, base_pow q i, base_pow q j, mul_assoc ((1 - q ^ 2 * u * grid q i) /
      (1 - q ^ 2 * u * grid q i * base q ^ k))]
  exact up_scalar (grid_pos hq i).ne' (grid_pos hq j).ne' (odd_gap hq N i)
    (gap hu i j) hu0 hs

private lemma coeff_aux {b q a z m n s t u : ℝ} (hb : b*q^2 = 1)
    (h₁ : 1-a*z ≠ 0) (h₂ : 1-b*z ≠ 0) :
    C q a (b*z) * (b*z*(m*(1-u*q*a*z))*(n*(1-u*q*z)) / (s*(1-a*z)*(t*(1-b*z)))) =
    F q u a z * (z*m*n/(s*t)) := by
  have hb0 : b ≠ 0 := left_ne_zero_of_mul_eq_one hb
  unfold C F
  rw [show a*q^2*(b*z) = a*z by linear_combination a*z*hb]
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (b*b⁻¹)*((1-a*z)*(1-a*z)⁻¹)*((1-b*z)*(1-b*z)⁻¹)*
        ((1-u*q*a*z)*(1-u*q*z)*z⁻¹*(z*m*n*(s⁻¹*t⁻¹))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hb0, mul_inv_cancel₀ h₁, mul_inv_cancel₀ h₂]; ring

lemma coeff_step (hq : 1 < q) (u : ℝ) (hk : k < N) :
    C q (grid q N) (base q ^ (k+1))*hypCoeff q u N (k+1) =
      F q u (grid q N) (base q^k)*hypCoeff q u N k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hb : base q*q^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq0)
  have h₁ : 1-grid q N*base q^k ≠ 0 := by
    rw [base_pow, ← div_eq_mul_inv]
    apply sub_ne_zero.mpr
    intro h
    exact (grid_lt hq hk).ne (by simpa using (eq_div_iff (grid_pos hq k).ne').mp h)
  have h₂ : 1-base q*base q^k ≠ 0 := by
    rw [← pow_succ', base_pow]
    exact sub_ne_zero.mpr (by simpa using
      (show grid q (k+1) ≠ 1 by rw [grid_succ]; exact sub_ne_zero.mp (grid_succ_ne hq k)))
  simp only [hypCoeff, poch_succ, pow_succ' (base q) k]
  exact coeff_aux hb h₁ h₂

private lemma step_aux {c f d d' p x y v w r s m n : ℝ} (he : c*d' = f*d) :
    c * (p*d'*(x*v*(y*w))/(r*m*(s*n))) =
      f * (v/m) * (w/n) * (p*d*(x*y)/(r*s)) := by
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination p*x*y*v*w*r⁻¹*s⁻¹*m⁻¹*n⁻¹*he

lemma hyp_step (hq : 1 < q) (u : ℝ) (i j : ℕ) (hk : k < N) :
    C q (grid q N) (base q ^ (k+1)) * hyp q u N i j (k+1) =
      F q u (grid q N) (base q^k) * R u (grid q i) (base q^k) *
      R u (grid q j) (base q^k) * hyp q u N i j k := by
  simp only [hyp, R, poch_succ]
  exact step_aux (coeff_step hq u hk)

def W (q a x : ℝ) := (x-q)*(x-a*q)/q

private lemma down_aux {x y a z t t' : ℝ} (hq : q ≠ 0)
    (hz : 1-u*(q^2*x)*z ≠ 0) (hx : q^2*u*x-y ≠ 0) (hy : q^2*u*y-q^2*x ≠ 0)
    (h : (x-a/q)*(1-q^2*x*z)*t = (q^2*x-1)*(1-q^2*u*x*z)*B q u x y*t') :
    (q^2*x-1)*(q^2*x/q-1)*t' = W q a (q^2*x) * R u (q^2*x) z * B q u y (q^2*x) * t := by
  have hB : B q u y (q^2*x) * B q u x y * q^2 = 1 := by
    unfold B
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hy hx)]
    ring
  rw [show q^2*u*x = u*(q^2*x) by ring] at h
  unfold W R
  calc
    _ = ((q^2*x-q)/q) * B q u y (q^2*x) * q^2 / (1-u*(q^2*x)*z) *
        ((q^2*x-1)*(1-u*(q^2*x)*z)*B q u x y*t') := by
          rw [div_mul_eq_mul_div, eq_div_iff hz, show (q^2*x-q)/q = q^2*x/q-1 by field_simp]
          linear_combination -(q^2*x-1)*(q^2*x/q-1)*(1-u*(q^2*x)*z)*t' * hB
    _ = _ := by rw [← h]; field_simp

lemma hyp_down (hq : 1 < q) (hu : Generic q u) (N i j k : ℕ) :
    (grid q i - 1)*(grid q i/q - 1)*hyp q u N (i-1) j k =
      W q (grid q N) (grid q i) * R u (grid q i) (base q^k) *
      B q u (grid q j) (grid q i) * hyp q u N i j k := by
  cases i with
  | zero =>
    cases k with
    | zero => simp [grid, R]
    | succ k => simp [hyp_zero (q := q) (u := u) hq N j (Nat.succ_pos k)]
  | succ i =>
    have hz := safe hq hu (i+1) k
    have hy := gap hu j (i+1)
    rw [grid_succ] at hz hy ⊢
    exact down_aux (zero_lt_one.trans hq).ne' hz (gap hu i j) hy (hyp_up hq hu N i j k)

end RamifiedSiegelSeries.Kernel

end

/-! # Local algebra of the telescoping certificate
The symmetric summands satisfy a discrete Green identity. The certificate for
the first variable uses just the summand and its upward shift. We split the
rational identity into low-degree steps, separating the shifts from the
symmetry of the residual coefficient.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Kernel

def V (q u a x z : ℝ) := q/z*(x-a*z)*(q^2*u*x*z-1)
def M (q a x : ℝ) := (x-1)*(a-x/q)+(a-x)*(x*q-1)
def residual (q u a x y z : ℝ) :=
  W q a x * R u x z * B q u y x + M q a x + V q u a x z * B q u x y +
    x/q*C q a z - F q u a z*x/q*(R u x z*R u y z-q^2*B q u x y*R u y z)

variable {q u a x y z t p : ℝ}

lemma upper_combine (hq : q ≠ 0) (hz : z ≠ 0) (hx : q^2*x-1 ≠ 0)
    (h : (x-a/q)*(1-q^2*x*z)*p = (q^2*x-1)*(1-q^2*u*x*z)*B q u x y*t) :
    (a-x)*(a-x*q)*p - q*x*C q a z*((x-a/q)/(q^2*x-1))*p =
      V q u a x z * B q u x y * t := by
  unfold C V
  calc
    _ = -q*(x-a*z)/(z*(q^2*x-1)) * ((x-a/q)*(1-q^2*x*z)*p) := by
      generalize hd : q^2*x-1 = d at hx ⊢
      field_simp
      subst d
      ring
    _ = _ := by rw [h]; field_simp; ring

lemma next_combine (hx : q^2*x-1 ≠ 0) (hu : 1-q^2*u*x*z ≠ 0)
    (h : (x-a/q)*(1-q^2*x*z)*p = (q^2*x-1)*(1-q^2*u*x*z)*B q u x y*t) :
    (x-a/q)/(q^2*x-1) * R u (q^2*x) z * p = B q u x y*t := by
  unfold R
  rw [show u*(q^2*x) = q^2*u*x by ring, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero hx hu), h]
  ring

private def splitTerm (q u a x y z : ℝ) :=
  (x-u*y)/q * ((q^2*x+y-(a+1)*q)*(1-y*z)+q^2*z*(x*y-a)*(1-u))/(1-u*y*z)

set_option maxHeartbeats 800000 in
private lemma split_eq (hq : q ≠ 0) (hz : z ≠ 0) (hy : 1-u*y*z ≠ 0)
    (hb : q^2*u*x-y ≠ 0) :
    B q u x y * (V q u a x z + (q*x*F q u a z - W q a y)*R u y z) =
      splitTerm q u a x y z := by
  unfold splitTerm B V F W R
  generalize ha : q^2*u*x-y = d at hb ⊢
  generalize he : 1-u*y*z = e at hy ⊢
  field_simp
  subst d e
  ring

set_option maxHeartbeats 1400000 in
private lemma balance_eq (hq : q ≠ 0) (hz : z ≠ 0) (hx : 1-u*x*z ≠ 0) (hy : 1-u*y*z ≠ 0) :
    splitTerm q u a x y z - splitTerm q u a y x z + M q a x - M q a y +
      (x-y)/q*(C q a z - F q u a z * R u x z * R u y z) = 0 := by
  unfold splitTerm M C F R
  generalize hd : 1-u*x*z = d at hx ⊢
  generalize he : 1-u*y*z = e at hy ⊢
  field_simp
  subst d e
  ring

set_option maxHeartbeats 600000 in
lemma residual_symm (hq : q ≠ 0) (hz : z ≠ 0) (hx : 1-u*x*z ≠ 0) (hy : 1-u*y*z ≠ 0)
    (hb : q^2*u*x-y ≠ 0) (hc : q^2*u*y-x ≠ 0) :
    residual q u a x y z = residual q u a y x z := by
  have h := balance_eq (a := a) hq hz hx hy
  rw [← split_eq hq hz hy hb, ← split_eq hq hz hx hc] at h
  unfold residual
  field_simp at h ⊢
  linear_combination h

end RamifiedSiegelSeries.Kernel

end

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

end

/-!
# From the two-variable kernel to the operator

All arguments in this file are polynomial in the spectral parameter.
The reversible weight changes the identity on the two variables of the
symmetric kernel into ordinary commutation of operators on column vectors.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Polynomial Finset

/-- The polynomial entries, before the common meromorphic scalar and the diagonal gauge. -/
def entry (q : ℝ) (N i k : ℕ) : ℝ[X] := C (weight q N k) * kernelPoly q N i k

/-- The polynomial whose value is the action of row i on the j-th column. -/
def rowValue (q : ℝ) (N i j : ℕ) : ℝ[X] :=
  ∑ k : Fin (N+1), entry q N i k * C (evenCol q N j k)

def kernelRow (q u : ℝ) (N i : ℕ) : Vec N :=
  cut N fun k => eval u (kernelPoly q N i k)

/-- Even block of the intertwiner with its common scalar and gauge removed. -/
def A (q u : ℝ) (N : ℕ) : Module.End ℝ (Vec N) :=
  LinearMap.pi fun i => pairing q N (kernelRow q u N i)

theorem A_apply (q u : ℝ) (N : ℕ) (v : Vec N) (i : Fin (N+1)) :
    A q u N v i = ∑ k : Fin (N+1), eval u (entry q N i k) * v k := by
  simp only [A, LinearMap.pi_apply, pairing_apply, kernelRow, cut, entry, eval_mul, eval_C]

theorem A_hypergeometric {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (N : ℕ)
    (v : Vec N) (i : Fin (N+1)) :
    A q u N v i = ∑ k : Fin (N+1), weight q N k * G q u N i k * v k := by
  simp only [A_apply, entry, eval_mul, eval_C, kernelPoly_eval hq hu]

theorem rowValue_eval (q u : ℝ) (N : ℕ) (i : Fin (N+1)) (j : ℕ) :
    eval u (rowValue q N i j) = A q u N (evenCol q N j) i := by
  simp only [rowValue, eval_finsetSum, eval_mul, eval_C, A_apply]

theorem A_first {q : ℝ} (hq : 1 < q) (N : ℕ) (u : ℝ) (v : Vec N) :
    A q u N v 0 = pairing q N (cut N (edge q u N)) v := by
  have he : kernelRow q u N 0 = cut N (edge q u N) := by
    funext k
    change eval u (kernelPoly q N 0 k) = edge q u N k
    rw [kernelPoly_symm hq, kernelPoly_zero_col hq]
    rfl
  change pairing q N (kernelRow q u N 0) v = _
  rw [he]

/-- Continuation of the two-variable identity even at the singular parameters. -/
theorem kernel_relation_poly {q : ℝ} (hq : 1 < q) {N : ℕ}
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    C (lower q i) * kernelPoly q N (i-1) j + C (middle q N i) * kernelPoly q N i j +
      C (upper q N i) * kernelPoly q N (i+1) j =
    C (lower q j) * kernelPoly q N i (j-1) + C (middle q N j) * kernelPoly q N i j +
      C (upper q N j) * kernelPoly q N i (j+1) := by
  apply eq_of_generic hq
  intro u hu
  simp only [eval_add, eval_mul, eval_C, kernelPoly_eval hq hu]
  exact G_comm hq hu hi hj

theorem kernelRow_L {q : ℝ} (hq : 1 < q) {N : ℕ}
    (u : ℝ) (i : Fin (N+1)) :
    lower q i • kernelRow q u N (i.val-1) + middle q N i • kernelRow q u N i +
      upper q N i • kernelRow q u N (i.val+1) = L q N (kernelRow q u N i) := by
  funext j
  have e := congrArg (eval u) (kernel_relation_poly hq
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))
  simp only [eval_add, eval_mul, eval_C] at e
  simp only [kernelRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, L_apply hq]
  exact e

theorem L_commute_A {q : ℝ} (hq : 1 < q) {N : ℕ}
    (u : ℝ) : Commute (L q N) (A q u N) := by
  apply LinearMap.ext
  intro v
  funext i
  change L q N (cut N (fun k => pairing q N (kernelRow q u N k) v)) i =
    pairing q N (kernelRow q u N i) (L q N v)
  rw [L_apply hq, ← pairing_L hq, ← kernelRow_L hq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

theorem last_row {q : ℝ} (hq : 1 < q) {N : ℕ}
    {j : ℕ} (hj : j ≤ N) : rowValue q N N j = spectralPoly q N j :=
  endpoint_evaluation hq hj (fun u => A q u N) (L_commute_A hq) (A_first hq N)
    _ (fun u => rowValue_eval q u N (Fin.last N) j)

/-- The identity in the polynomial ring, including all columns by reflection. -/
theorem diagonal_polynomial {q : ℝ} (hq : 1 < q) {N : ℕ}
    (i : Fin (N+1)) {j : ℕ} (hj : j ≤ 2*N) :
    rowValue q N i j = spectralPoly q N (min j (2*N-j)) * C (evenCol q N j i) := by
  have ht : min j (2*N-j) ≤ N := by omega
  have he : evenCol q N (min j (2*N-j)) = evenCol q N j := by
    rcases le_total j (2*N-j) with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', evenCol_reflect hq hj]
  apply eq_of_generic hq
  intro u _
  rw [eval_mul, eval_C, ← last_row hq ht, rowValue_eval,
    show eval u (rowValue q N N (min j (2*N-j))) = _ from
      rowValue_eval q u N (Fin.last N) (min j (2*N-j)), he]
  exact congrFun (diagonal_of_commute hq _ (L_commute_A hq u) hj) i

end RamifiedSiegelSeries

end

/-!
# Scalar normalization of the even eigenvalues

We first compare the polynomial factors without dividing by any of them.
Consequently the cleared ratio remains valid even where the displayed
hypergeometric quotient for a given column has a removable singularity.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

open Finset

namespace Normalization

variable {K : Type*} [Field K]

def poch (b z : K) (n : ℕ) : K := ∏ k ∈ range n, (1 - z * b ^ k)

def base (q : K) : K := (q ^ 2)⁻¹

@[simp] theorem poch_zero (b z : K) : poch b z 0 = 1 := by simp [poch]

theorem poch_succ (b z : K) (k : ℕ) :
    poch b z (k + 1) = poch b z k * (1 - z * b ^ k) := prod_range_succ _ _

def spectral (q u : K) (N j : ℕ) : K :=
  ∏ k ∈ range N, if k < N - j then
      (q ^ (2 * k + 1) * u - 1) / (q ^ (2 * k + 1) - 1)
    else (q ^ (2 * k + 1) - u) / (q ^ (2 * k + 1) - 1)

theorem spectral_zero_col (q u : K) (N : ℕ) :
    spectral q u N 0 = ∏ k ∈ range N, (q ^ (2 * k + 1) * u - 1) / (q ^ (2 * k + 1) - 1) := by
  refine prod_congr rfl fun k hk ↦ ite_eq_left ?_
  exact mem_range.mp hk

/-- Common normalization of the even intertwiner. The sign is essential for odd `N`. -/
def evenScalar (q u : K) (N : ℕ) : K :=
  (-1) ^ N * poch (base q) (1 / q) N / (q ^ (N * (N - 1)) * poch (base q) u N)

/-- Eigenvalue of the normalized intertwiner on the constant column. -/
def lambdaZero (q u : K) (N : ℕ) : K :=
  poch (base q) (1 / (u * q)) N / poch (q ^ 2) (1 / u) N

/-- Ratio from the constant column to column `j` on the regular locus. -/
def lambdaRatio (q u : K) (N j : ℕ) : K :=
  (1 / u) ^ j * poch (q ^ 2) (u * q / q ^ (2 * N)) j /
    poch (q ^ 2) (q / (q ^ (2 * N) * u)) j

private theorem flip_base {q u : K} (hq : q ≠ 0) (hu : u ≠ 0) (N : ℕ) :
    q ^ (N * (N - 1)) * poch (base q) u N =
    (-1) ^ N * u ^ N * poch (q ^ 2) (1 / u) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have he : (N + 1) * (N + 1 - 1) = N * (N - 1) + 2 * N := by
      cases N <;> simp
      ring
    have hs : q ^ (2 * N) * (1 - u * base q ^ N) =
        -u * (1 - 1 / u * (q ^ 2) ^ N) := by
      rw [pow_mul, base, inv_pow]
      field_simp
      ring
    rw [he, pow_add, poch_succ, poch_succ, mul_mul_mul_comm, ih, hs, pow_succ, pow_succ u]
    ring

/-- Reversing the base removes the sign and the power of `q` together. -/
theorem evenScalar_eq {q u : K} (hq : q ≠ 0) (hu : u ≠ 0) (N : ℕ) :
    evenScalar q u N = poch (base q) (1 / q) N / (u ^ N * poch (q ^ 2) (1 / u) N) := by
  unfold evenScalar
  rw [flip_base hq hu, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero N (neg_ne_zero.mpr one_ne_zero))]

theorem evenScalar_spectral_zero {q u : K} (hq0 : q ≠ 0) (hq : ∀ k : ℕ, q ^ (2 * k + 1) ≠ 1) (hu : u ≠ 0) (N : ℕ) :
    evenScalar q u N * spectral q u N 0 = lambdaZero q u N := by
  have h : poch (base q) (1 / q) N * spectral q u N 0 =
      u ^ N * poch (base q) (1 / (u * q)) N := by
    rw [spectral_zero_col, show u ^ N = ∏ _k ∈ range N, u by simp]
    unfold poch
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro k _
    have hk := sub_ne_zero.mpr (hq k)
    rw [base, inv_pow, ← pow_mul]
    field_simp [hk]
    rw [pow_succ]
    ring
  rw [evenScalar_eq hq0 hu, div_mul_eq_mul_div, h, mul_div_mul_left _ _ (pow_ne_zero N hu)]
  rfl

private theorem spectral_swap (q u : K) {N j : ℕ} (hj : j < N) :
    (q ^ (2 * (N - (j + 1)) + 1) * u - 1) * spectral q u N (j + 1) =
      (q ^ (2 * (N - (j + 1)) + 1) - u) * spectral q u N j := by
  let k := N - (j + 1)
  let f (t r : ℕ) := if r < N - t then
      (q ^ (2 * r + 1) * u - 1) / (q ^ (2 * r + 1) - 1)
    else (q ^ (2 * r + 1) - u) / (q ^ (2 * r + 1) - 1)
  have hk : k ∈ range N := mem_range.mpr (by unfold k; omega)
  have hs : ∏ r ∈ (range N).erase k, f (j + 1) r = ∏ r ∈ (range N).erase k, f j r := by
    refine prod_congr rfl fun r hr ↦ ?_
    have hrk : r ≠ N - (j + 1) := (mem_erase.mp hr).1
    simp only [f, show r < N - (j + 1) ↔ r < N - j by omega]
  change (q ^ (2 * k + 1) * u - 1) * (∏ r ∈ range N, f (j + 1) r) =
      (q ^ (2 * k + 1) - u) * (∏ r ∈ range N, f j r)
  rw [← mul_prod_erase _ (f (j + 1)) hk, ← mul_prod_erase _ (f j) hk, hs]
  have hk₁ : ¬ k < N - (j + 1) := lt_irrefl _
  have hk₂ : k < N - j := by unfold k; omega
  simp only [f, ite_eq_right hk₁, ite_eq_left hk₂]
  ring

/-- At the halfway point the next column reverses rather than adds a factor.
The same adjacent-column relation applies in both directions. -/
private theorem spectral_step {q u : K} (hq : q ≠ 0) (hu : u ≠ 0) {N j : ℕ} (hj : j < 2 * N) :
    u * (1 - q / (q ^ (2 * N) * u) * (q ^ 2) ^ j) *
        spectral q u N (min (j + 1) (2 * N - (j + 1))) =
    (1 - u * q / q ^ (2 * N) * (q ^ 2) ^ j) * spectral q u N (min j (2 * N - j)) := by
  by_cases h : j < N
  · have hk : q ^ (2 * N) = q * (q ^ 2) ^ j * q ^ (2 * (N - (j + 1)) + 1) := by
      rw [← pow_mul, ← pow_succ', ← pow_add, show 2 * j + 1 + (2 * (N - (j + 1)) + 1) = 2 * N by omega]
    rw [min_eq_left (by omega), min_eq_left (by omega), hk]
    field_simp
    rw [mul_comm u]
    exact spectral_swap q u h
  · have hk : q / q ^ (2 * N) * (q ^ 2) ^ j = q ^ (2 * (j - N) + 1) := by
      rw [← pow_mul, div_mul_eq_mul_div, ← pow_succ', div_eq_iff (pow_ne_zero _ hq),
        ← pow_add, show 2 * (j - N) + 1 + 2 * N = 2 * j + 1 by omega]
    have h₁ : u * (1 - q / (q ^ (2 * N) * u) * (q ^ 2) ^ j) = u - q ^ (2 * (j - N) + 1) := by
      rw [← hk]
      field_simp
    have h₂ : 1 - u * q / q ^ (2 * N) * (q ^ 2) ^ j = 1 - q ^ (2 * (j - N) + 1) * u := by
      rw [← hk]
      ring
    have hs := spectral_swap q u (N := N) (j := 2 * N - (j + 1)) (by omega)
    rw [show 2 * N - (j + 1) + 1 = 2 * N - j by omega,
      show N - (2 * N - j) = j - N by omega] at hs
    rw [min_eq_right (by omega), min_eq_right (by omega), h₁, h₂,
      ← neg_sub, neg_mul, ← neg_sub _ (1 : K), neg_mul, hs]

/-- Ratio identity after clearing the denominators of the column factors. -/
theorem spectral_ratio_cleared {q u : K} (hq : q ≠ 0) (hu : u ≠ 0) {N j : ℕ} (hj : j ≤ 2 * N) :
    (u ^ j * poch (q ^ 2) (q / (q ^ (2 * N) * u)) j) * spectral q u N (min j (2 * N - j)) =
    poch (q ^ 2) (u * q / q ^ (2 * N)) j * spectral q u N 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, poch_succ, poch_succ, mul_mul_mul_comm, mul_assoc, spectral_step hq hu hj,
      mul_left_comm, ih (Nat.le_of_succ_le hj)]
    ring

/-- The polynomial product agrees with the predicted shifted-factorial
eigenvalue whenever the ratio is defined. -/
theorem evenScalar_spectral_fold {q u : K}
    (hq0 : q ≠ 0) (hq : ∀ k : ℕ, q ^ (2 * k + 1) ≠ 1) (hu : u ≠ 0) {N j : ℕ}
    (hj : j ≤ 2 * N) (hden : poch (q ^ 2) (q / (q ^ (2 * N) * u)) j ≠ 0) :
    evenScalar q u N * spectral q u N (min j (2 * N - j)) =
      lambdaZero q u N * lambdaRatio q u N j := by
  rw [← evenScalar_spectral_zero hq0 hq hu, mul_assoc]
  congr 1
  have hs := spectral_ratio_cleared hq0 hu hj
  unfold lambdaRatio
  rw [one_div, inv_pow, inv_mul_eq_div, div_div, ← mul_div_assoc,
    eq_div_iff (mul_ne_zero (pow_ne_zero j hu) hden), mul_comm, hs, mul_comm]

end Normalization

abbrev cPoch (b z : ℂ) (n : ℕ) := Normalization.poch b z n
abbrev cSpectral (q u : ℂ) (N j : ℕ) := Normalization.spectral q u N j
abbrev cEvenScalar (q u : ℂ) (N : ℕ) := Normalization.evenScalar q u N
abbrev cLambdaZero (q u : ℂ) (N : ℕ) := Normalization.lambdaZero q u N
abbrev cLambdaRatio (q u : ℂ) (N j : ℕ) := Normalization.lambdaRatio q u N j

/-- Up to a factor common to all columns, the parameter inversion gives the
inverse spectrum. No nonvanishing assumption on the factors is needed. -/
theorem cSpectral_inversion (q u : ℂ) (N j : ℕ) (hu : u ≠ 0) :
    cSpectral q u N j * cSpectral q u⁻¹ N j = cSpectral q u N 0 * cSpectral q u⁻¹ N 0 := by
  unfold cSpectral
  rw [Normalization.spectral_zero_col, Normalization.spectral_zero_col]
  unfold Normalization.spectral
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro k _
  split
  · rfl
  · rw [div_mul_div_comm, div_mul_div_comm]
    congr 1
    field_simp

theorem cEvenScalar_spectral_fold {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) {N j : ℕ}
    (hj : j ≤ 2 * N) (hden : cPoch ((q : ℂ) ^ 2) (q / ((q : ℂ) ^ (2 * N) * u)) j ≠ 0) :
    cEvenScalar q u N * cSpectral q u N (min j (2 * N - j)) =
      cLambdaZero q u N * cLambdaRatio q u N j := by
  apply Normalization.evenScalar_spectral_fold _ _ hu hj hden
  · exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  · intro k
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    exact (one_lt_pow₀ hq (Nat.succ_ne_zero (2 * k))).ne'

theorem cEvenScalar_spectral {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) {N j : ℕ}
    (hj : j ≤ N) (hden : cPoch ((q : ℂ) ^ 2) (q / ((q : ℂ) ^ (2 * N) * u)) j ≠ 0) :
    cEvenScalar q u N * cSpectral q u N j = cLambdaZero q u N * cLambdaRatio q u N j := by
  have h := cEvenScalar_spectral_fold hq hu (show j ≤ 2 * N by omega) hden
  rw [min_eq_left (by omega)] at h
  exact h

abbrev evenScalar (q u : ℝ) (N : ℕ) := Normalization.evenScalar q u N
abbrev lambdaZero (q u : ℝ) (N : ℕ) := Normalization.lambdaZero q u N
abbrev lambdaRatio (q u : ℝ) (N j : ℕ) := Normalization.lambdaRatio q u N j

theorem evenScalar_spectral {q u : ℝ} (hq : 1 < q) (hu : u ≠ 0) {N j : ℕ}
    (hj : j ≤ N) (hden : poch (q ^ 2) (q / (q ^ (2 * N) * u)) j ≠ 0) :
    evenScalar q u N * spectral q u N j = lambdaZero q u N * lambdaRatio q u N j := by
  have h := Normalization.evenScalar_spectral_fold (zero_lt_one.trans hq).ne'
    (fun k ↦ (one_lt_pow₀ hq (Nat.succ_ne_zero (2 * k))).ne') hu (show j ≤ 2 * N by omega) hden
  rw [min_eq_left (by omega)] at h
  exact h

end RamifiedSiegelSeries

end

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

end

/-!
# The terminating ₄φ₃ at a complex parameter

The series stops at `min i j`. Only the factors actually occurring in its
two parameter-dependent denominators have to be nonzero. At exceptional
parameters one can use the polynomial expression directly.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset Polynomial

/-- Even kernel with the reversible measure removed. The first factor is
the prefactor, and the sum is the finite balanced ₄φ₃ of base `q⁻²`. -/
def cG (q : ℝ) (u : ℂ) (N i j : ℕ) : ℂ :=
  let b : ℂ := base q
  b ^ (i * j) * (cPoch b (u * grid q j) i * cPoch b (u * grid q i) j) /
    (cPoch b (grid q N / q : ℝ) i * cPoch b (grid q N / q : ℝ) j) *
    ∑ k ∈ range (min i j + 1),
      b ^ k * cPoch b (u * q * grid q N) k * cPoch b (u * q) k *
        cPoch b (grid q i) k * cPoch b (grid q j) k /
      (cPoch b (grid q N) k * cPoch b b k *
        (cPoch b (u * grid q i) k * cPoch b (u * grid q j) k))

private theorem evalComplex_C (u : ℂ) (x : ℝ) : eval₂RingHom Complex.ofRealHom u (C x) = x :=
  eval₂_C Complex.ofRealHom u

theorem ofReal_poch (b x : ℝ) (k : ℕ) : (poch b x k : ℂ) = cPoch b x k := by
  change Complex.ofRealHom (∏ r ∈ range k, (1 - x * b ^ r)) = _
  rw [map_prod]
  simp only [map_sub, map_one, map_mul, map_pow]
  rfl

private theorem cPochPoly_eval (u : ℂ) (b y : ℝ) (k i : ℕ) :
    eval₂RingHom Complex.ofRealHom u (pochPoly b y k i) =
      ∏ r ∈ Ico k i, (1 - u * y * (b : ℂ) ^ r) := by
  have hx : eval₂RingHom Complex.ofRealHom u X = u := eval₂_X Complex.ofRealHom u
  simp only [pochPoly, map_prod, map_sub, map_one, map_mul, hx, evalComplex_C,
    Complex.ofReal_pow, mul_assoc]

private theorem cPochPoly_eval_zero (u : ℂ) (b y : ℝ) (i : ℕ) :
    eval₂RingHom Complex.ofRealHom u (pochPoly b y 0 i) = cPoch b (u * y) i := by
  rw [cPochPoly_eval, Nat.Ico_zero_eq_range]
  rfl

private theorem cPochPoly_cancel (u : ℂ) (b y : ℝ) {k i : ℕ} (hi : k ≤ i) :
    cPoch b (u * y) k * eval₂RingHom Complex.ofRealHom u (pochPoly b y k i) =
      cPoch b (u * y) i := by
  rw [cPochPoly_eval]
  exact prod_range_mul_prod_Ico _ hi

/-- Agreement on the entrywise regular locus. -/
theorem cKernelPoly_eval_entry (q : ℝ) (u : ℂ) (N i j : ℕ) (hq : 1 < q)
    (hu : ∀ r s : ℕ, (r = i ∨ r = j) → s < min i j → u * (grid q r : ℂ) ≠ grid q s)
    (hij : min i j ≤ N) :
    eval₂RingHom Complex.ofRealHom u (kernelPoly q N i j) = cG q u N i j := by
  have hcut : kernelPoly q N i j = ∑ k ∈ range (min i j + 1), hypPoly q N i j k := by
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ hij)) ?_
    intro k _ hk
    rw [mem_range] at hk
    exact ite_eq_right (by omega)
  rw [hcut, map_sum]
  unfold cG
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  rw [mem_range] at hk
  have hki : k ≤ i := by omega
  have hkj : k ≤ j := by omega
  have hne (r : ℕ) (hr : r = i ∨ r = j) :
      cPoch (base q) (u * grid q r) k ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun s hs ↦ ?_
    rw [mem_range] at hs
    rw [← Complex.ofReal_pow, Kernel.base_pow, Complex.ofReal_inv, ← div_eq_mul_inv]
    apply sub_ne_zero.mpr
    intro h
    have hgs := Complex.ofReal_ne_zero.mpr (Kernel.grid_pos hq s).ne'
    exact hu r s hr (by omega) (by simpa using (eq_div_iff hgs).mp h |>.symm)
  rw [hypPoly, ite_eq_left ⟨hki, hkj⟩]
  simp only [map_mul, evalComplex_C, cPochPoly_eval_zero, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, ofReal_poch]
  conv_rhs => rw [mul_div_assoc', ← div_div]
  rw [
    eq_div_iff (mul_ne_zero (hne i (.inl rfl)) (hne j (.inr rfl))),
    ← cPochPoly_cancel u (base q) (grid q j) hki,
    ← cPochPoly_cancel u (base q) (grid q i) hkj, ← mul_assoc u (q : ℂ) (grid q N)]
  simp only [div_eq_mul_inv]
  ring

/-- A single finite set of exclusions suffices for all entries of the block. -/
theorem cKernelPoly_eval (q : ℝ) (u : ℂ) (N i j : ℕ) (hq : 1 < q)
    (hu : ∀ r s : ℕ, r ≤ N → s < N → u * (grid q r : ℂ) ≠ (grid q s : ℂ))
    (hi : i ≤ N) (hj : j ≤ N) :
    eval₂RingHom Complex.ofRealHom u (kernelPoly q N i j) = cG q u N i j := by
  apply cKernelPoly_eval_entry q u N i j hq _ (by omega)
  intro r s hr hs
  exact hu r s (by omega) (by omega)

end RamifiedSiegelSeries

end

/-!
# Entrywise form and the finite functional equation

The raw expression is only used at parameters where its denominators
are regular. The action of the continued matrix can instead be read
directly from the polynomial eigenvalues.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Matrix

/-- Entry of the balanced ₄φ₃ formula in the original normalization.
Input indices i and j correspond to 2i and 2j in degree 2N. -/
def fourPhiThree (q : ℝ) (u β : ℂ) (N i j : ℕ) : ℂ :=
  let b : ℂ := base q
  let a : ℂ := grid q N
  let x : ℂ := grid q i
  let y : ℂ := grid q j
  β^(2*N+2*i-2*j) * cEvenScalar q u N * b^(i*j+j) *
    (cPoch b (u*y) i / cPoch b (a/q) i) *
    (cPoch b a j * cPoch b (u*x) j / (cPoch b (1/q) j * cPoch b b j)) *
    ∑ k ∈ range (min i j+1),
      b^k * cPoch b (u*q*a) k * cPoch b (u*q) k * cPoch b x k * cPoch b y k /
        (cPoch b a k * cPoch b b k * (cPoch b (u*x) k * cPoch b (u*y) k))

theorem odd_poch_ne {q : ℝ} (hq : 1 < q) (N i : ℕ) :
    poch (base q) (grid q N/q) i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro k _
  rw [Kernel.base_pow, ← div_eq_mul_inv]
  exact sub_ne_zero.mpr fun he => Kernel.odd_gap hq N k
    (sub_eq_zero.mpr (by simpa using (eq_div_iff (Kernel.grid_pos hq k).ne').mp he))

private theorem assemble {d : ℂ} (hd : d ≠ 0)
    (B c e f g a p t x z r s : ℂ) :
    B*c*(e/f*(g*a*d/p*(t*(x*z)/(r*d)*s))) =
      B*e/f*c*(t*g)*(x/r)*(a*z/p)*s := by
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (d*d⁻¹)*(B*e*f⁻¹*c*(t*g)*(x*r⁻¹)*(a*z*p⁻¹)*s) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd, one_mul]

theorem M_entry {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0) (u : ℂ) {N : ℕ}
    (i j : Fin (N+1))
    (hu : ∀ r s : ℕ, (r = i.val ∨ r = j.val) → s < min i.val j.val →
      u * (grid q r : ℂ) ≠ grid q s) :
    M q u β N i j = fourPhiThree q u β N i j := by
  have hβpow : β^(2*N+2*i.val-2*j.val) = β^(2*N)*β^(2*i.val)/β^(2*j.val) := by
    rw [eq_div_iff (pow_ne_zero _ hβ), ← pow_add, Nat.sub_add_cancel (by omega), pow_add]
  have hd : cPoch (base q) ((grid q N : ℂ)/q) j.val ≠ 0 := by
    rw [← Complex.ofReal_div, ← ofReal_poch]
    exact Complex.ofReal_ne_zero.mpr (odd_poch_ne hq N j)
  have he : specialize u (kernelPoly q N i j) = cG q u N i j :=
    cKernelPoly_eval_entry q u N i j hq hu (by omega)
  simp only [M, Matrix.smul_apply, smul_eq_mul, block, of_apply, entry, map_mul, specialize_C, he]
  unfold weight fourPhiThree cG
  simp only [hβpow, pow_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    ofReal_poch, Complex.ofReal_one]
  exact assemble hd _ _ _ _ _ _ _ _ _ _ _ _

/-- Direct finite-sum statement for every original column on the regular locus. -/
theorem fourPhiThree_eigen {q : ℝ} (hq : 1 < q) {u β : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    {N m : ℕ} (hm : m ≤ 2*N) (i : Fin (N+1))
    (hreg : ∀ r s : ℕ, s < r → r ≤ N → u * (grid q r : ℂ) ≠ grid q s)
    (hden : cPoch ((q:ℂ)^2) (q/((q:ℂ)^(2*N)*u)) m ≠ 0) :
    ∑ j : Fin (N+1), fourPhiThree q u β N i j * cEvenCol q β N m j =
      β^(2*N) * cLambdaZero q u N * cLambdaRatio q u N m * cEvenCol q β N m i := by
  have he := congrFun (M_eigen hq hβ hu hm hden) i
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro j _
  exact congrArg (· * cEvenCol q β N m j) (M_entry hq hβ u i j
    (fun r s hr hs => hreg r s (by omega) (by omega))).symm

/-- Composition under u ↦ u⁻¹ is scalar. No spectral factor is canceled. -/
theorem M_inversion {q : ℝ} (hq : 1 < q) {β u : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    (N : ℕ) :
    M q u β N * M q u⁻¹ β N =
      ((β^(2*N) * cLambdaZero q u N) * (β^(2*N) * cLambdaZero q u⁻¹ N)) • (1 : Square N) := by
  have he (v : ℂ) (hv : v ≠ 0) :
      cEvenScalar q v N * cSpectral q v N 0 = cLambdaZero q v N := by
    apply Normalization.evenScalar_spectral_zero _ _ hv
    · exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
    intro k
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    exact (one_lt_pow₀ hq (Nat.succ_ne_zero (2*k))).ne'
  rw [M, M, smul_mul_assoc, mul_smul_comm, block_inversion hq hβ hu, smul_smul, smul_smul,
    ← he u hu, ← he u⁻¹ (inv_ne_zero hu)]
  congr 1
  ring

end RamifiedSiegelSeries

end

/-! # The second, asymmetric hypergeometric presentation

Here the terminating parameters are indexed by `i` and `N-j`.
As in the symmetric presentation, the column weight has been removed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

def oldHyp (q u : ℝ) (N i j k : ℕ) : ℝ :=
  let b := base q
  let a := grid q N
  let x := grid q i
  let y := grid q j
  (poch b (1/(q*a)) i / poch b (b/u) i) *
  (poch b (u*x) j / poch b (a*x/q) j) *
  (b^k * poch b (u*q*a) k * poch b (a/(u*q)) k /
    (poch b (a/q) k * poch b a k * poch b b k)) *
  (poch b x k * poch b (a/y) k / poch b (a*x/q/y) k)

def oldG (q u : ℝ) (N i j : ℕ) : ℝ :=
  ∑ k ∈ range (N+1), oldHyp q u N i j k

namespace Old

def C (q a z : ℝ) := (1-z)*(1-a*q^2*z)*(1-a*q*z)/z
def F (q u a z : ℝ) := (1-u*q*a*z)*(1-a/(u*q)*z)/z

end Old
end RamifiedSiegelSeries

end

/-! # Algebra of the asymmetric kernel certificate -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old

def M (q a x : ℝ) := (x-1)*(a-x/q)+(a-x)*(x*q-1)

def T (q u a x y z : ℝ) :=
  F q u a z * (x/q*((1-x*z)*(y-a*z)/(y-a*x*z/q)) -
    q^2*u*x^2*(y-a*z)/(a*(q^2*u*x-y)) + y*(1-x*z)/(q^2*u*x-y))

private def px (q a x z : ℝ) :=
  a^2*q^2*x*z^2 - a^2*q^2*x*z + a^2*z - a*q*x*z - a*x*z + q*x^2

private def ly (q a y z : ℝ) :=
  a*q^2*y*z^2 - a*q^2*y*z - q*y*z + q + y^2*z - y*z

variable {q u a x y z t p m : ℝ}

private lemma up_combine (hz : z ≠ 0) (hx : q^2*x-1 ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t) :
    (a-x)*(a-x*q)*p - C q a z*(q*x^2/(q^2*x-1))*p =
      q*u*(a*q*x*z-y)*px q a x z/(a*z*(q^2*u*x-y))*t := by
  calc
    _ = -px q a x z / (z*(q^2*x-1)) * ((1-q^2*x*z)*p) := by
      unfold px C
      generalize he : q^2*x-1 = e at hx ⊢
      field_simp
      subst e
      ring
    _ = _ := by
      rw [hp]
      generalize he : q^2*x-1 = e at hx ⊢
      simp only [div_eq_mul_inv, mul_inv]
      field_simp
      ring

private lemma left_combine (hq : q ≠ 0) (hz : z ≠ 0) (hy : y-a*q^2 ≠ 0)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y)*t) :
    -((y-1)*(y/q-1))*m - C q a z*(y/(y-a*q^2))*m =
      -(a*q*x*z-y)*ly q a y z/(q*z*(q^2*u*x-y))*t := by
  calc
    _ = -ly q a y z / (q*z*(y-a*q^2)) * ((y-a*q^2*z)*m) := by
      unfold ly C
      generalize he : y-a*q^2 = e at hy ⊢
      field_simp
      subst e
      ring
    _ = _ := by
      rw [hm]
      generalize he : y-a*q^2 = e at hy ⊢
      simp only [div_eq_mul_inv, mul_inv]
      field_simp

set_option maxHeartbeats 2000000 in
private lemma residue (hq : q ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hg : q^2*u*x-y ≠ 0) (hd : a*x*z-q*y ≠ 0) :
    a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y)) + M q a x - M q a y -
      q*(q*y-a)*(y-a*z)*(u*x-y)/(a*x*z-q*y) + C q a z * (x/q) +
      q*u*(a*q*x*z-y)*px q a x z/(a*z*(q^2*u*x-y)) +
      -(a*q*x*z-y)*ly q a y z/(q*z*(q^2*u*x-y)) = T q u a x y z := by
  unfold T C F M px ly
  rw [show y-a*x*z/q = -(a*x*z-q*y)/q by field_simp; ring]
  generalize he : q^2*u*x-y = e at hg ⊢
  generalize hf : a*x*z-q*y = f at hd ⊢
  field_simp
  subst e f
  ring

lemma local_relation (hq : q ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hx : q^2*x-1 ≠ 0) (hy : y-a*q^2 ≠ 0)
    (hg : q^2*u*x-y ≠ 0) (hd : a*x*z-q*y ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * t) :
    a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y))*t + M q a x*t + (a-x)*(a-x*q)*p -
      ((y-1)*(y/q-1)*m + M q a y*t + q*(q*y-a)*(y-a*z)*(u*x-y)/(a*x*z-q*y)*t) +
      C q a z * (x/q*t - q*x^2/(q^2*x-1)*p - y/(y-a*q^2)*m) = T q u a x y z * t := by
  linear_combination up_combine hz hx hp + left_combine hq hz hy hm +
    t * residue hq hu ha hz hg hd



private lemma next_up (hx : q^2*x-1 ≠ 0) (he : y-a*q*x*z ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t) :
    q*x^2/(q^2*x-1) * ((1-q^2*x*z)*(y-a*z)/(y-a*q*x*z)) * p =
      q^2*u*x^2*(y-a*z)/(a*(q^2*u*x-y))*t := by
  calc
    _ = q*x^2/(q^2*x-1)*((y-a*z)/(y-a*q*x*z))*((1-q^2*x*z)*p) := by ring
    _ = _ := by
      rw [hp]
      generalize hf : q^2*x-1 = f at hx ⊢
      generalize hg : y-a*q*x*z = g at he ⊢
      field_simp

private lemma next_left (hy : y-a*q^2 ≠ 0) (he : y-a*q*x*z ≠ 0)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * t) :
    y/(y-a*q^2) * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * m =
      -(y*(1-x*z)/(q^2*u*x-y))*t := by
  calc
    _ = y/(y-a*q^2)*((1-x*z)/(y-a*q*x*z))*((y-a*q^2*z)*m) := by ring
    _ = _ := by
      rw [hm, show a*q*x*z-y = -(y-a*q*x*z) by ring]
      generalize hf : y-a*q^2 = f at hy ⊢
      generalize hg : y-a*q*x*z = g at he ⊢
      field_simp

set_option maxHeartbeats 400000 in
lemma shifted_relation {c t' p' m' : ℝ} (hq : q ≠ 0)
    (hx : q^2*x-1 ≠ 0) (hy : y-a*q^2 ≠ 0) (he : y-a*q*x*z ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * t)
    (ht' : c*t' = F q u a z * ((1-x*z)*(y-a*z)/(y-a*x*z/q)) * t)
    (hp' : c*p' = F q u a z * ((1-q^2*x*z)*(y-a*z)/(y-a*(q^2*x)*z/q)) * p)
    (hm' : c*m' = F q u a z * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * m) :
    c*(x/q*t' - q*x^2/(q^2*x-1)*p' - y/(y-a*q^2)*m') = T q u a x y z*t := by
  rw [show a*(q^2*x)*z/q = a*q*x*z by field_simp] at hp'
  rw [mul_sub, mul_sub, mul_left_comm c _ t', mul_left_comm c _ p', mul_left_comm c _ m',
    ht', hp', hm']
  unfold T
  linear_combination -F q u a z * next_up hx he hp - F q u a z * next_left hy he hm

end RamifiedSiegelSeries.Old

end

/-!
# Column shifts of the asymmetric presentation

The terminating factor indexed by `N - j` can vanish. We keep the
shift in cross-multiplied form, dividing only by the nonvanishing odd
factor for the upward shift and the generic factor for the downward one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old

variable {q u : ℝ} {N i j k : ℕ}

lemma old_gap (hq : 1 < q) (N i j k : ℕ) :
    grid q N * grid q i * base q ^ k - q * grid q j ≠ 0 := by
  have hq0 := (zero_lt_one.trans hq).ne'
  rw [Kernel.base_pow, ← div_eq_mul_inv]
  intro h
  have he := (div_eq_iff (Kernel.grid_pos hq k).ne').mp (sub_eq_zero.mp h)
  apply Kernel.odd_gap hq (N+i) (j+k)
  rw [sub_eq_zero, eq_div_iff hq0]
  simp only [grid, pow_add] at he ⊢
  rw [he]
  ring

private lemma cross_scalar {a x y z A B m n f p p' d d' : ℝ}
    (hq : q ≠ 0) (hy : y ≠ 0) (hgap : a * x * z - q * y ≠ 0)
    (hp : (1 - a/y*z) * p = (1 - a/y) * p')
    (hd : (1 - a*x/q/y*z) * d = (1 - a*x/q/y) * d') :
    (y-a)*(a*x*z-q*y) *
      (A * (m*(1-u*x*y⁻¹)/(n*(1-a*x/q*y⁻¹))) * B * (f*p'/d')) =
    q*(u*x-y)*(y-a*z) * (A * (m/n) * B * (f*p/d)) := by
  have hgap' : 1 - a*x/q/y*z ≠ 0 := by
    intro h
    exact hgap (by
      have hh := (eq_div_iff (mul_ne_zero hq hy)).mp
        (show (1 : ℝ) = a*x*z/(q*y) by rw [sub_eq_zero.mp h]; field_simp)
      exact sub_eq_zero.mpr (by simpa using hh.symm))
  have hinv : (1-a*x/q/y*z) * (1-a*x/q/y)⁻¹ * d'⁻¹ = d⁻¹ := by
    rw [mul_assoc, ← mul_inv, ← hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ hgap', one_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv,
    show y-a = y*(1-a/y) by field_simp,
    show a*x*z-q*y = -(q*y)*(1-a*x/q/y*z) by field_simp; ring,
    show u*x-y = -y*(1-u*x/y) by field_simp; ring,
    show y-a*z = y*(1-a/y*z) by field_simp]
  calc
    _ = -q*y^2*(1-u*x/y) * ((1-a/y)*p') *
        ((1-a*x/q/y*z)*(1-a*x/q/y)⁻¹*d'⁻¹) * (A*(m/n)*B*f) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [hinv, ← hp]
      simp only [div_eq_mul_inv]
      ring

private lemma cross (hq : 1 < q) (u : ℝ) (N i j k : ℕ) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (y-a)*(a*x*z-q*y) * oldHyp q u N i (j+1) k =
      q*(u*x-y)*(y-a*z) * oldHyp q u N i j k := by
  have hs (w : ℝ) : w / grid q (j+1) = w / grid q j * base q := by
    rw [Kernel.grid_succ]
    simp only [base, div_eq_mul_inv, mul_inv]
    ring
  simp only [oldHyp, poch_succ, hs, Kernel.base_pow q j]
  exact cross_scalar (zero_lt_one.trans hq).ne' (Kernel.grid_pos hq j).ne'
    (old_gap hq N i j k) (Kernel.poch_shift _ _ _) (Kernel.poch_shift _ _ _)

lemma right (hq : 1 < q) (_hu : Generic q u) (_hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (_hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    ((a-y)*(a-q*y)) * oldHyp q u N i (j+1) k =
      q*(q*y-a)*(y-a*z)*(u*x-y)/(a*x*z-q*y) * oldHyp q u N i j k := by
  dsimp only
  rw [div_mul_eq_mul_div, eq_div_iff (old_gap hq N i j k)]
  linear_combination (q*grid q j-grid q N) * cross hq u N i j k

lemma left (hq : 1 < q) (hu : Generic q u) (_hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (_hk : k ≤ N) (hj0 : 0 < j) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (y-a*q^2*z) * oldHyp q u N i (j-1) k =
      (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * oldHyp q u N i j k := by
  dsimp only
  rw [div_mul_eq_mul_div, eq_div_iff (Kernel.gap hu i j)]
  obtain _ | j := j
  · omega
  rw [Kernel.grid_succ, Nat.succ_sub_one]
  linear_combination -q^3 * cross hq u N i j k

end RamifiedSiegelSeries.Old

end

/-!
# Shifts in the first row index of the original kernel

The growing terminating parameter is handled by the polynomial identity
`Kernel.x_shift`. We retain the vanishing factor on the left of the forward
shift. In particular the step at `k = i+1` requires no inverse of zero.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Old

open Finset Kernel

variable {q u : ℝ} {N i j k : ℕ}

private theorem odd_succ_ne (hq : 1 < q) (N i j k : ℕ) :
    q * grid q N * grid q i * base q ^ k - grid q j ≠ 0 := by
  have he := old_gap hq N (i + 1) j k
  rw [grid_succ] at he
  intro h
  apply he
  linear_combination q * h

private lemma odd_safe (hq : 1 < q) (N i j k : ℕ) :
    1 - q * grid q N * grid q i / grid q j * base q ^ k ≠ 0 := by
  rw [div_mul_eq_mul_div, ne_eq, sub_eq_zero, eq_div_iff (grid_pos hq j).ne', one_mul]
  exact (sub_ne_zero.mp (odd_succ_ne hq N i j k)).symm

private lemma shift_denom {v w : ℝ} (he : w * base q = v)
    (hk : 1 - w * base q ^ k ≠ 0) :
    poch (base q) w k = ((1 - w) / (1 - w * base q ^ k)) * poch (base q) v k := by
  rw [div_mul_eq_mul_div, eq_div_iff hk, mul_comm, poch_shift, he]

private lemma ratio {H J y z : ℝ} (hH : H ≠ 0) (hJ : J ≠ 0) (hy : y ≠ 0)
    (hH1 : H - 1 ≠ 0) (hJ1 : J - 1 ≠ 0) (hHy : H - y ≠ 0) (hJy : J - y ≠ 0) :
    ((1 - J⁻¹) / (1 - H⁻¹)) * ((1 - H) / (1 - H * y⁻¹)) *
        ((1 - J) / (1 - J * y⁻¹))⁻¹ * ((1 - J / y) / (1 - J / y * z))⁻¹ =
      -(H / J * (y - J * z) / (H - y)) := by
  rw [inv_div, inv_div, show 1 - J / y = -(J - y) / y by field_simp; ring,
    show 1 - H * y⁻¹ = -(H - y) / y by field_simp; ring,
    show 1 - H⁻¹ = (H - 1) / H by field_simp,
    show 1 - J = -(J - 1) by ring]
  field_simp
  ring

private lemma up_scalar {H J y z Q D p s e m t F f f' g : ℝ}
    (hH : H ≠ 0) (hJ : J ≠ 0) (hy : y ≠ 0)
    (hH1 : H - 1 ≠ 0) (hJ1 : J - 1 ≠ 0) (hHy : H - y ≠ 0) (hJy : J - y ≠ 0)
    (hf : (1 - D) * f' = (1 - Q) * f) :
    (1 - D) * (p * (1 - J⁻¹) / (s * (1 - H⁻¹)) *
      ((1 - H) / (1 - H * y⁻¹) * e / ((1 - J) / (1 - J * y⁻¹) * m)) *
      F * (f' * g / ((1 - J / y) / (1 - J / y * z) * t))) =
    (H / J * (y - J * z) / (H - y)) * (Q - 1) * (p / s * (e / m) * F * (f * g / t)) := by
  calc
    _ = ((1 - J⁻¹) / (1 - H⁻¹)) * ((1 - H) / (1 - H * y⁻¹)) *
        ((1 - J) / (1 - J * y⁻¹))⁻¹ * ((1 - J / y) / (1 - J / y * z))⁻¹ *
        ((1 - D) * f') * (p / s * (e / m) * F * (g / t)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
    _ = _ := by rw [ratio hH hJ hy hH1 hJ1 hHy hJy, hf]; ring

private theorem down_scalar {x y z a t t' : ℝ}
    (hq : q ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0)
    (hx : u*x-y ≠ 0) (hz : a*x*z-q*y ≠ 0)
    (ht : (1-x*z) * t = q*u*(x-1)*(y-a*x*z/q)/(a*(u*x-y)) * t') :
    (x-1)*(x/q-1)*t' = a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y)) * t := by
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (mul_ne_zero hq hu) hz)]
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha hx)] at ht
  field_simp at ht
  field_simp
  linear_combination (x-q)*ht

private lemma up_aux (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (N i j k : ℕ) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (1 - q^2*x*z) * oldHyp q u N (i+1) j k =
      q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * oldHyp q u N i j k := by
  dsimp only
  have hq0 := (zero_lt_one.trans hq).ne'
  have hx := (grid_pos hq i).ne'
  have hy := (grid_pos hq j).ne'
  have ha := (grid_pos hq N).ne'
  have h₁ : 1 - q*grid q N*grid q i*base q^j ≠ 0 := by
    simpa [grid] using odd_safe hq N i 0 j
  have h₂ := odd_safe hq N i j k
  have h₃ : q * grid q N * grid q i - grid q j ≠ 0 := by
    simpa using odd_succ_ne hq N i j 0
  have h₄ : q * grid q N * grid q i - 1 ≠ 0 := by
    simpa [grid] using odd_succ_ne hq N i 0 0
  have h₅ : q^2*u*grid q i - 1 ≠ 0 := by simpa [grid] using gap hu i 0
  have hs : grid q N * grid q (i+1) / q = q * grid q N * grid q i := by
    rw [grid_succ]
    field_simp
  have hd : (q * grid q N * grid q i) * base q = grid q N * grid q i / q := by
    unfold base
    field_simp
  have hd' : q * grid q N * grid q i / grid q j * base q =
      grid q N * grid q i / q / grid q j := by rw [div_mul_eq_mul_div, hd]
  have hA : 1 / (q * grid q N) * base q ^ i = (q * grid q N * grid q i)⁻¹ := by
    rw [base_pow, one_div, ← mul_inv]
  have hB : base q / u * base q ^ i = (q ^ 2 * u * grid q i)⁻¹ := by
    rw [base_pow, base, div_eq_mul_inv, mul_inv, mul_inv]
  have hC : q*u*(q^2*grid q i-1)*(grid q j-grid q N*q*grid q i*base q^k) /
      (grid q N*(q^2*u*grid q i-grid q j)) =
      (q^2*u*grid q i/(q*grid q N*grid q i) * (grid q j-q*grid q N*grid q i*base q^k) /
        (q^2*u*grid q i-grid q j)) * (q^2*grid q i-1) := by
    rw [mul_comm (grid q N) q]
    field_simp
  unfold oldHyp
  dsimp only
  rw [hC, poch_succ, poch_succ, hA, hB, u_shift hq hu, hs,
    shift_denom hd h₁, shift_denom hd' h₂, base_pow q j]
  exact up_scalar (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) hu0) hx)
    (mul_ne_zero (mul_ne_zero hq0 ha) hx) hy h₅ h₄ (gap hu i j) h₃ (x_shift hq i k)

lemma up (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (_hi : i < N) (_hj : j ≤ N) (_hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (1 - q^2*x*z) * oldHyp q u N (i+1) j k =
      q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * oldHyp q u N i j k :=
  up_aux hq hu hu0 N i j k

lemma down (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (_hi : i < N) (_hj : j ≤ N) (_hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (x-1)*(x/q-1)*oldHyp q u N (i-1) j k =
      a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y)) * oldHyp q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  dsimp only
  cases i with
  | zero =>
    cases k with
    | zero => simp [grid]
    | succ k =>
      have hz : poch (base q) 1 (k + 1) = 0 :=
        prod_eq_zero (mem_range.mpr (Nat.succ_pos k)) (by simp)
      simp [oldHyp, hz, show grid q 0 = 1 by simp [grid]]
  | succ i =>
    rw [Nat.add_sub_cancel]
    apply down_scalar hq0 hu0 (grid_pos hq N).ne' (sub_ne_zero.mpr (hu (i+1) j))
      (old_gap hq N (i+1) j k)
    have hs := up_aux hq hu hu0 N i j k
    dsimp only at hs
    rw [grid_succ, show grid q N * (q^2*grid q i) * base q^k / q =
      grid q N * q * grid q i * base q^k by field_simp, ← mul_assoc u, mul_comm u]
    exact hs

end RamifiedSiegelSeries.Old

end

/-! The summation step and the boundary row of the asymmetric kernel. -/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old
open Finset
variable {q u : ℝ} {N i j k : ℕ}

private theorem stepRatio (q a x z : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (1-a/y*z)/(1-a*x/q/y*z) = (y-a*z)/(y-a*x*z/q) := by
  rw [show 1-a/y*z = (y-a*z)/y by field_simp,
      show 1-a*x/q/y*z = (y-a*x*z/q)/y by field_simp,
      div_div_div_cancel_right₀ hy]

private theorem ratio_step {a b x y z : ℝ} (hy : y ≠ 0) (hz : z = b^k) :
    (poch b x (k+1)*poch b (a/y) (k+1)/poch b (a*x/q/y) (k+1)) =
    ((1-x*z)*(y-a*z)/(y-a*x*z/q)) * (poch b x k*poch b (a/y) k/poch b (a*x/q/y) k) := by
  rw [mul_div_assoc (1-x*z), ← stepRatio q a x z hy, hz]
  simp only [poch_succ, div_eq_mul_inv, mul_inv]
  ring

private theorem coeff {b a z m n p r s : ℝ} (hq : q ≠ 0) (hb : b*q^2 = 1)
    (h₁ : 1-a*z ≠ 0) (h₂ : 1-b*z ≠ 0) (h₃ : 1-a/q*z ≠ 0) :
    C q a (b*z) * (b*z*(m*(1-u*q*a*z))*(n*(1-a/(u*q)*z)) /
      (p*(1-a/q*z)*(r*(1-a*z))*(s*(1-b*z)))) =
    F q u a z * (z*m*n/(p*r*s)) := by
  have hb0 := left_ne_zero_of_mul_eq_one hb
  unfold C F
  rw [show a*q^2*(b*z) = a*z by linear_combination a*z*hb,
    show a*q*(b*z) = a/q*z by
      rw [div_mul_eq_mul_div, eq_div_iff hq]
      linear_combination a*z*hb]
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (b*b⁻¹)*((1-a*z)*(1-a*z)⁻¹)*((1-b*z)*(1-b*z)⁻¹)*((1-a/q*z)*(1-a/q*z)⁻¹)*
        ((1-u*q*a*z)*(1-a/(u*q)*z)*z⁻¹*(z*m*n*((p⁻¹*r⁻¹)*s⁻¹))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hb0, mul_inv_cancel₀ h₁, mul_inv_cancel₀ h₂,
        mul_inv_cancel₀ h₃]; ring

theorem step (hq : 1<q) (_hu : Generic q u) (_hu0 : u ≠ 0) (i j : ℕ) (hk : k < N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q^k
    C q a (base q^(k+1))*oldHyp q u N i j (k+1) =
      F q u a z * ((1-x*z)*(y-a*z)/(y-a*x*z/q)) * oldHyp q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hb : base q*q^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq0)
  have h₁ : 1-grid q N*base q^k ≠ 0 := by
    rw [Kernel.base_pow, ← div_eq_mul_inv]
    exact sub_ne_zero.mpr (fun he =>
      (Kernel.grid_lt hq hk).ne (by simpa using (eq_div_iff (Kernel.grid_pos hq k).ne').mp he))
  have h₂ : 1-base q*base q^k ≠ 0 := by
    rw [← pow_succ', Kernel.base_pow]
    apply sub_ne_zero.mpr
    have ht : 1 < grid q (k+1) := by simpa [grid] using Kernel.grid_lt hq (Nat.succ_pos k)
    exact (inv_lt_one_of_one_lt₀ ht).ne'
  have h₃ : 1-grid q N/q*base q^k ≠ 0 := by
    rw [Kernel.base_pow, ← div_eq_mul_inv]
    exact sub_ne_zero.mpr fun he => Kernel.odd_gap hq N k
      (sub_eq_zero.mpr (by simpa using (eq_div_iff (Kernel.grid_pos hq k).ne').mp he))
  simp only [oldHyp]
  rw [ratio_step (Kernel.grid_pos hq j).ne' (rfl : base q^k = _)]
  simp only [poch_succ, pow_succ' (base q) k]
  rw [← mul_assoc, mul_left_comm (C _ _ _), coeff hq0 hb h₁ h₂ h₃]
  ring

theorem first (q u : ℝ) (N j : ℕ) :
    oldG q u N 0 j = poch (base q) u j / poch (base q) (grid q N/q) j := by
  unfold oldG
  rw [sum_eq_single 0]
  · simp [oldHyp, grid]
  · intro k _ hk
    have hz : poch (base q) (grid q 0) k = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp [grid])
    simp [oldHyp, hz]
  · simp

end RamifiedSiegelSeries.Old

end

/-!
# Extending the left shift to the boundary

At column zero the lower coefficient is zero, so the action of the
operator does not see the value of the missing column. We choose that
value by the same shift identity as in the interior. This preserves the
summation step for the telescoping proof.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old

variable {q u : ℝ} {N i j k : ℕ}

def prev (q u : ℝ) (N i j k : ℕ) : ℝ :=
  let a := grid q N
  let x := grid q i
  let y := grid q j
  let z := base q ^ k
  if j = 0 then
    (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y)/(y-a*q^2*z) * oldHyp q u N i j k
  else oldHyp q u N i (j-1) k

private lemma endpoint_gap (hq : 1 < q) (hk : k ≤ N) :
    grid q 0 - grid q N * q^2 * base q^k ≠ 0 := by
  rw [mul_comm (grid q N), ← Kernel.grid_succ, Kernel.base_pow, ← div_eq_mul_inv]
  exact sub_ne_zero.mpr fun h => (Kernel.grid_lt hq (Nat.lt_succ_of_le hk)).ne
    (by simpa [grid] using (eq_div_iff (Kernel.grid_pos hq k).ne').mp h)

lemma prev_left (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (hi : i < N)
    (hj : j ≤ N) (hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (y-a*q^2*z) * prev q u N i j k =
      (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * oldHyp q u N i j k := by
  by_cases h : j = 0
  · subst j
    simp only [prev, ite_true]
    rw [← mul_assoc, mul_div_cancel₀ _ (endpoint_gap hq hk)]
  · simp only [prev, ite_eq_right h]
    exact left hq hu hu0 hi hj hk (Nat.pos_of_ne_zero h)

lemma prev_lower (_hq : 1 < q) (_hu : Generic q u) (_hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (_hk : k ≤ N) :
    let y := grid q j
    (y-1)*(y/q-1)*oldHyp q u N i (j-1) k = (y-1)*(y/q-1)*prev q u N i j k := by
  by_cases h : j = 0
  · simp [h, grid]
  · simp [prev, h]

private lemma ghost_scalar {s t y F H w A B : ℝ} (hs : y - s ≠ 0) (ht : y - t ≠ 0) :
    A*(t-y)/B/(y-s) * (F*(w*(y-s)/(y-t))*H) = -(A/B)*F*w*H := by
  rw [show t-y = -(y-t) by ring]
  field_simp

private lemma ghost (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (i : ℕ) (hk : k < N) :
    let a := grid q N
    let x := grid q i
    let y := grid q 0
    let z := base q ^ k
    C q a (base q^(k+1))*prev q u N i 0 (k+1) =
      F q u a z * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * prev q u N i 0 k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have h₁ : grid q 0 - grid q N * base q ^ k ≠ 0 := by
    rw [Kernel.base_pow, ← div_eq_mul_inv]
    exact sub_ne_zero.mpr fun h => (Kernel.grid_lt hq hk).ne
      (by simpa [grid] using (eq_div_iff (Kernel.grid_pos hq k).ne').mp h)
  have h₂ : grid q 0 - grid q N * grid q i * base q ^ k / q ≠ 0 :=
    sub_ne_zero.mpr fun h => old_gap hq N i 0 k (sub_eq_zero.mpr
      (by simpa only [mul_comm q] using ((eq_div_iff hq0).mp h).symm))
  have h₃ : grid q 0 - grid q N * q * grid q i * base q ^ k ≠ 0 := by
    intro h
    have he := old_gap hq N (i+1) 0 k
    rw [Kernel.grid_succ] at he
    exact he (by linear_combination -q * h)
  have ht : grid q N * q * grid q i * base q ^ (k+1) =
      grid q N * grid q i * base q ^ k / q := by
    rw [pow_succ, base]
    field_simp
  have hs : grid q N * q ^ 2 * base q ^ (k+1) = grid q N * base q ^ k := by
    rw [pow_succ (base q) k, base]
    field_simp
  simp only [prev, ite_true, ht, hs]
  rw [mul_left_comm (C _ _ _), step hq hu hu0 i 0 hk, ghost_scalar h₁ h₂]
  rw [mul_left_comm (F _ _ _ _ * _), ghost_scalar (endpoint_gap hq hk.le) h₃]

lemma prev_step (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (hk : k < N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    C q a (base q^(k+1))*prev q u N i j (k+1) =
      F q u a z * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * prev q u N i j k := by
  cases j with
  | zero => exact ghost hq hu hu0 i hk
  | succ j =>
    have hq0 := (zero_lt_one.trans hq).ne'
    have hratio (a x y z : ℝ) :
        (1-x*z)*(q^2*y-a*q^2*z)/(q^2*y-a*q*x*z) = (1-x*z)*(y-a*z)/(y-a*x*z/q) := by
      rw [show q^2*y-a*q^2*z = q^2*(y-a*z) by ring,
        show q^2*y-a*q*x*z = q^2*(y-a*x*z/q) by field_simp,
        mul_left_comm (1-x*z), mul_div_mul_left _ _ (pow_ne_zero 2 hq0)]
    simp only [prev, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Kernel.grid_succ, hratio]
    exact step hq hu hu0 i j hk

end RamifiedSiegelSeries.Old

end

/-! # Asymmetric kernel: telescoping up to the last row
To identify the kernel by propagation from row zero, one only needs the
intertwining equation for rows `i < N`. This range also ensures the term at
`k = N` vanishes. The certificate mixes the upward shift in the first
coordinate and the downward shift in the second.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

namespace Old

variable {q u : ℝ} {N i j k : ℕ}

def cert (q u : ℝ) (N i j k : ℕ) : ℝ :=
  let a := grid q N
  let x := grid q i
  let y := grid q j
  C q a (base q^k) * (x/q*oldHyp q u N i j k -
    q*x^2/(q^2*x-1)*oldHyp q u N (i+1) j k - y/(y-a*q^2)*prev q u N i j k)

lemma end_zero (hq : 1 < q) (u : ℝ) (N i j : ℕ) : cert q u N i j (N+1) = 0 := by
  have ha : grid q N*q^2*base q^(N+1) = 1 := by
    rw [mul_comm (grid q N), ← Kernel.grid_succ, Kernel.base_pow,
      mul_inv_cancel₀ (Kernel.grid_pos hq _).ne']
  simp [cert, C, ha]

private lemma gap_top (hq : 1 < q) (hj : j ≤ N) : grid q j - grid q N*q^2 ≠ 0 := by
  rw [mul_comm (grid q N), ← Kernel.grid_succ]
  exact sub_ne_zero.mpr (Kernel.grid_lt hq (Nat.lt_succ_of_le hj)).ne

private lemma gap_next (hq : 1 < q) (N i j k : ℕ) :
    grid q j - grid q N*q*grid q i*base q^k ≠ 0 := by
  have hd := old_gap hq N (i+1) j k
  rw [Kernel.grid_succ] at hd
  intro he
  exact hd (by linear_combination -q*he)

private lemma cert_next (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (hi : i < N) (hj : j ≤ N) (hk : k ≤ N) :
    cert q u N i j (k+1) =
      T q u (grid q N) (grid q i) (grid q j) (base q^k) * oldHyp q u N i j k := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [end_zero hq]
    have hz : poch (base q) (grid q i) k = 0 := by
      refine prod_eq_zero (mem_range.mpr hi) ?_
      simp [Kernel.base_pow, (Kernel.grid_pos hq i).ne']
    simp [oldHyp, hz]
  · have hs := step hq hu hu0 (i+1) j hk
    dsimp only at hs
    rw [Kernel.grid_succ] at hs
    exact shifted_relation (zero_lt_one.trans hq).ne' (Kernel.grid_succ_ne hq i)
      (gap_top hq hj) (gap_next hq N i j k)
      (up hq hu hu0 hi hj hk.le) (prev_left hq hu hu0 hi hj hk.le)
      (step hq hu hu0 i j hk) hs (prev_step hq hu hu0 hi hj hk)

lemma telescope (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (hi : i < N) (hj : j ≤ N) (hk : k ≤ N) :
    lower q i * oldHyp q u N (i-1) j k + middle q N i * oldHyp q u N i j k +
      upper q N i * oldHyp q u N (i+1) j k -
      (lower q j * oldHyp q u N i (j-1) k + middle q N j * oldHyp q u N i j k +
        upper q N j * oldHyp q u N i (j+1) k) =
      cert q u N i j (k+1) - cert q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hz : base q ^ k ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hq0))
  have hr := right hq hu hu0 hi hj hk
  have hd := down hq hu hu0 hi hj hk
  have hl := prev_lower hq hu hu0 hi hj hk
  dsimp only at hr hd hl
  rw [eq_sub_iff_add_eq, cert_next hq hu hu0 hi hj hk]
  simp only [lower, upper, middle, show ∀ n : ℕ, q^(2*n) = grid q n from fun n ↦ pow_mul q 2 n]
  rw [show grid q N - grid q j * q = grid q N - q * grid q j by ring, hr, hd, hl]
  exact local_relation hq0 hu0 (Kernel.grid_pos hq N).ne' hz
    (Kernel.grid_succ_ne hq i) (gap_top hq hj) (Kernel.gap hu i j) (old_gap hq N i j k)
    (up hq hu hu0 hi hj hk) (prev_left hq hu hu0 hi hj hk)

end Old

theorem oldG_comm {q u : ℝ} {N i j : ℕ}
    (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (hi : i < N) (hj : j ≤ N) :
    lower q i * oldG q u N (i-1) j + middle q N i * oldG q u N i j +
      upper q N i * oldG q u N (i+1) j =
    lower q j * oldG q u N i (j-1) + middle q N j * oldG q u N i j +
      upper q N j * oldG q u N i (j+1) := by
  have ht := sum_congr (rfl : range (N+1) = range (N+1))
    (fun k h ↦ Old.telescope hq hu hu0 hi hj (Nat.le_of_lt_succ (mem_range.mp h)))
  rw [sum_range_sub, Old.end_zero hq, show Old.cert q u N i j 0 = 0 by
    simp [Old.cert, Old.C], sub_zero] at ht
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at ht
  exact sub_eq_zero.mp ht

end RamifiedSiegelSeries

end

/-!
# Common scalar in the original presentation

Reversing the order of the factors changes the base from `q⁻²` to `q²`.
The further change to a shifted factorial in `u` introduces the sign
`(-1)^N` proved in `Normalization.evenScalar_eq`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

/-- Common scalar prior to reversing the factors. For `N = 0` the products are empty. -/
def cOldScalar (q u : ℂ) (N : ℕ) : ℂ :=
  u⁻¹ ^ N * cPoch ((q ^ 2)⁻¹) (1 / q) N /
    cPoch ((q ^ 2)⁻¹) (q ^ (2 * (N - 1)) / u) N

theorem cOldScalar_eq {q u : ℂ} (hq : q ≠ 0) (hu : u ≠ 0) (N : ℕ) :
    cOldScalar q u N = cEvenScalar q u N := by
  have h : cPoch ((q ^ 2)⁻¹) (q ^ (2 * (N - 1)) / u) N = cPoch (q ^ 2) (1 / u) N := by
    unfold cPoch Normalization.poch
    rw [← prod_range_reflect (fun r ↦ 1 - 1 / u * (q ^ 2) ^ r)]
    refine prod_congr rfl ?_
    intro k hk
    have hk' : k ≤ N - 1 := by rw [mem_range] at hk; omega
    rw [pow_mul, inv_pow, pow_sub₀ _ (pow_ne_zero 2 hq) hk']
    ring
  rw [cOldScalar, h, cEvenScalar, Normalization.evenScalar_eq hq hu, inv_pow, inv_mul_eq_div,
    div_div]
  rfl

end RamifiedSiegelSeries

end

/-!
# Two terminating ₄φ₃ expressions for the same kernel

Comparing the first rows is immediate. Both arrays satisfy the same
two-variable equation, whose upper coefficient in row i is nonzero for
i < N. Hence the first row propagates through the square. No transformation
formula for basic hypergeometric series is assumed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

/-- Transformation between series terminating at min(i,N-j) and min(i,j). -/
theorem oldG_eq_G {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    oldG q u N i j = G q u N i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    cases i with
    | zero => rw [Old.first, G_symm, G_zero_col]
    | succ i =>
      have h := oldG_comm hq hu hu0 hi hj
      have h' := G_comm hq hu (show i ≤ N by omega) hj
      have ht : upper q N j * oldG q u N i (j+1) = upper q N j * G q u N i (j+1) := by
        by_cases e : j = N
        · simp [upper, e]
        · rw [ih i (by omega) (by omega) (by omega)]
      rw [ht, ih (i-1) (by omega) (by omega) hj, ih i (by omega) (by omega) hj,
        ih i (by omega) (by omega) (show j-1 ≤ N by omega), ← h'] at h
      exact mul_left_cancel₀ (upper_pos hq hi).ne' (add_left_cancel h)

end RamifiedSiegelSeries

end

/-!
# Clearing the parameter denominators of the asymmetric kernel

In row `i` the denominator is the product of `X - b^(r+1)` for `r < i`.
For the reciprocal parameter in the summand of order `k` we use the same
construction, multiplied by `X^(i-k)`. This works because the factor
indexed by `i` terminates the sum at `k = i` at the latest.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Polynomial Finset

/-- Polynomial obtained by clearing the reciprocal parameter in a shifted factorial. -/
def reciprocalPoch (b y : ℝ) (i : ℕ) : ℝ[X] :=
  ∏ r ∈ range i, (X - C (y * b^r))

def oldDenominator (q : ℝ) (i : ℕ) : ℝ[X] :=
  reciprocalPoch (base q) (base q) i

def oldTermPoly (q : ℝ) (N i j k : ℕ) : ℝ[X] :=
  let b := base q
  let a := grid q N
  let x := grid q i
  let y := grid q j
  if k ≤ i then
    C (poch b (1/(q*a)) i) *
    (pochPoly b x 0 j * C (poch b (a*x/q) j)⁻¹) *
    (C (b^k) * pochPoly b (q*a) 0 k * (reciprocalPoch b (a/q) k * X^(i-k)) *
      C (poch b (a/q) k * poch b a k * poch b b k)⁻¹) *
    C (poch b x k * poch b (a/y) k / poch b (a*x/q/y) k)
  else 0

def oldNumerator (q : ℝ) (N i j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (N + 1), oldTermPoly q N i j k

/-- The asymmetric summand at a complex parameter. -/
def cOldHyp (q : ℝ) (u : ℂ) (N i j k : ℕ) : ℂ :=
  let b : ℂ := base q
  let a : ℂ := grid q N
  let x : ℂ := grid q i
  let y : ℂ := grid q j
  (cPoch b (1/(q*a)) i / cPoch b (b/u) i) *
  (cPoch b (u*x) j / cPoch b (a*x/q) j) *
  (b^k * cPoch b (u*q*a) k * cPoch b (a/(u*q)) k /
    (cPoch b (a/q) k * cPoch b a k * cPoch b b k)) *
  (cPoch b x k * cPoch b (a/y) k / cPoch b (a*x/q/y) k)

/-- The original asymmetric terminating series with its column weight removed. -/
def cOldG (q : ℝ) (u : ℂ) (N i j : ℕ) : ℂ :=
  ∑ k ∈ range (N + 1), cOldHyp q u N i j k

private theorem eval_reciprocal {u : ℂ} (hu0 : u ≠ 0) (b y : ℝ) (i : ℕ) :
    specialize u (reciprocalPoch b y i) = u ^ i * cPoch b (y/u) i := by
  simp only [reciprocalPoch, map_prod, map_sub, specialize_X, specialize_C,
    Complex.ofReal_mul, Complex.ofReal_pow]
  trans ∏ r ∈ range i, u * (1 - y / u * (b : ℂ) ^ r)
  · refine prod_congr rfl fun r _ => ?_
    field_simp
  · rw [prod_mul_distrib, prod_const, card_range]
    rfl

theorem cOldDenominator_ne {q : ℝ} {u : ℂ} (hu0 : u ≠ 0) (i : ℕ)
    (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    specialize u (oldDenominator q i) ≠ 0 := by
  rw [oldDenominator, eval_reciprocal hu0]
  exact mul_ne_zero (pow_ne_zero _ hu0) hd

private theorem eval_forward (u : ℂ) (b y : ℝ) (i : ℕ) :
    specialize u (pochPoly b y 0 i) = cPoch b (u * y) i := by
  simp only [pochPoly, Nat.Ico_zero_eq_range, map_prod, map_sub, map_one, map_mul,
    specialize_X, specialize_C, Complex.ofReal_pow,
    cPoch, Normalization.poch, mul_assoc]

private theorem term_scalar {a b d e f g h p r s t w : ℂ} (hd : d ≠ 0)
    (hp : p * r = s) :
    a * (b * t⁻¹) * (e * f * (p * g * r) * h⁻¹) * w =
      s * d * (a / d * (b / t) * (e * f * g / h) * w) := by
  rw [mul_right_comm p g r, hp]
  simp only [div_eq_mul_inv]
  field_simp

private theorem oldTermPoly_eval {q : ℝ} (hq : 1 < q) {u : ℂ} (hu0 : u ≠ 0)
    (N i j k : ℕ) (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    specialize u (oldTermPoly q N i j k) =
      specialize u (oldDenominator q i) * cOldHyp q u N i j k := by
  simp only [oldTermPoly]
  split
  · rename_i hi
    simp only [oldDenominator, map_mul, map_pow, specialize_X, specialize_C,
      eval_reciprocal hu0, eval_forward, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_div, Complex.ofReal_one, ofReal_poch, cOldHyp]
    rw [← mul_assoc u (q : ℂ) (grid q N), div_div (grid q N : ℂ) q u, mul_comm (q : ℂ) u]
    exact term_scalar hd (by rw [← pow_add, Nat.add_sub_of_le hi])
  · rename_i hi
    have hz : cPoch (base q) (grid q i) k = 0 := by
      rw [← ofReal_poch]
      have : poch (base q) (grid q i) k = 0 :=
        prod_eq_zero (mem_range.mpr (show i < k by omega))
          (by simp [Kernel.base_pow, (Kernel.grid_pos hq i).ne'])
      rw [this, Complex.ofReal_zero]
    simp [cOldHyp, hz]

theorem cOldG_eval {q : ℝ} (hq : 1 < q) {u : ℂ} (hu0 : u ≠ 0)
    (N i j : ℕ) (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    cOldG q u N i j = specialize u (oldNumerator q N i j) /
      specialize u (oldDenominator q i) := by
  rw [eq_div_iff (cOldDenominator_ne hu0 i hd), mul_comm, oldNumerator, cOldG, map_sum, mul_sum]
  exact sum_congr rfl fun k _ => (oldTermPoly_eval hq hu0 N i j k hd).symm

private theorem ofReal_oldG (q u : ℝ) (N i j : ℕ) :
    (oldG q u N i j : ℂ) = cOldG q u N i j := by
  change Complex.ofRealHom (∑ k ∈ range (N+1), oldHyp q u N i j k) = _
  rw [map_sum, cOldG]
  refine sum_congr rfl fun k _ => ?_
  change (oldHyp q u N i j k : ℂ) = _
  simp only [oldHyp, cOldHyp, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one, ofReal_poch]

private theorem real_regular {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (i : ℕ) :
    cPoch (base q) ((base q : ℂ)/u) i ≠ 0 := by
  rw [← Complex.ofReal_div, ← ofReal_poch, Complex.ofReal_ne_zero]
  refine prod_ne_zero_iff.mpr fun r _ => sub_ne_zero.mpr fun h => ?_
  rw [div_mul_eq_mul_div, ← pow_succ', Kernel.base_pow, eq_div_iff hu0, one_mul] at h
  apply hu (r+1) 0
  rw [h, inv_mul_cancel₀ (Kernel.grid_pos hq _).ne']
  simp [grid]

theorem oldNumerator_eval {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (N i j : ℕ) :
    eval u (oldNumerator q N i j) = eval u (oldDenominator q i) * oldG q u N i j := by
  have he (p : ℝ[X]) : ((eval u p : ℝ) : ℂ) = specialize u p :=
    (eval₂_at_apply Complex.ofRealHom u).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, he, he, ofReal_oldG, cOldG_eval hq (Complex.ofReal_ne_zero.mpr hu0)
    N i j (real_regular hq hu hu0 i), mul_div_cancel₀ _ (cOldDenominator_ne
      (Complex.ofReal_ne_zero.mpr hu0) i (real_regular hq hu hu0 i))]

end RamifiedSiegelSeries

end

/-! # Original asymmetric expression and its diagonalization -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Polynomial Matrix

/-- A polynomial transformation identity, with the asymmetric denominator cleared. -/
theorem oldNumerator_eq {q : ℝ} (hq : 1 < q) {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    oldNumerator q N i j = oldDenominator q i * kernelPoly q N i j := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  apply eq_of_generic hq
  intro u hu
  by_cases hu0 : u = 0
  · simp [hu0]
  rw [eval_mul, eval_mul, eval_mul, kernelPoly_eval hq hu, oldNumerator_eval hq hu hu0,
    oldG_eq_G hq hu hu0 hi hj]

theorem cOldG_eq {q : ℝ} (hq : 1 < q) {u : ℂ} (hu : u ≠ 0)
    {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    cOldG q u N i j = specialize u (kernelPoly q N i j) := by
  rw [cOldG_eval hq hu _ _ _ hd, oldNumerator_eq hq hi hj, map_mul,
    mul_div_cancel_left₀ _ (cOldDenominator_ne hu i hd)]

theorem cOldG_termination {q : ℝ} (hq : 1 < q) (u : ℂ) {N i j : ℕ} (hj : j ≤ N) :
    cOldG q u N i j = ∑ k ∈ range (min i (N-j) + 1), cOldHyp q u N i j k := by
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ (by omega))) ?_
  intro k _ hk
  rw [mem_range] at hk
  have hz (d : ℕ) (hd : d < k) : cPoch (base q) (grid q d) k = 0 := by
    rw [← ofReal_poch]
    have h : poch (base q) (grid q d) k = 0 := prod_eq_zero (mem_range.mpr hd)
      (by simp [Kernel.base_pow, (Kernel.grid_pos hq d).ne'])
    rw [h, Complex.ofReal_zero]
  by_cases e : i < k
  · simp [cOldHyp, hz _ e]
  have he : (grid q N : ℂ) / grid q j = grid q (N-j) := by
    rw [← Complex.ofReal_div, grid, grid, grid, pow_sub₀ _ (pow_ne_zero 2
      (zero_lt_one.trans hq).ne') hj, div_eq_mul_inv]
  simp [cOldHyp, he, hz (N-j) (by omega)]

/-- Original even matrix. The factor 'weight' includes both (q^(2N); b)_j
and (q^(2N-1); b)_j, and the power b^j. The sum is the asymmetric formula. -/
def originalEntry (q : ℝ) (u β : ℂ) (N i j : ℕ) : ℂ :=
  β^(2*N+2*i-2*j) * cOldScalar q u N * weight q N j *
    ∑ k ∈ range (min i (N-j)+1), cOldHyp q u N i j k

theorem originalEntry_eq {q : ℝ} (hq : 1 < q) {u β : ℂ} (hu : u ≠ 0) (hβ : β ≠ 0)
    {N : ℕ} (i j : Fin (N+1)) (hd : cPoch (base q) ((base q:ℂ)/u) i.val ≠ 0) :
    originalEntry q u β N i j = M q u β N i j := by
  have hβpow : β^(2*N+2*i.val-2*j.val) = β^(2*N)*β^(2*i.val)/β^(2*j.val) := by
    rw [eq_div_iff (pow_ne_zero _ hβ), ← pow_add, Nat.sub_add_cancel (by omega), pow_add]
  rw [originalEntry, ← cOldG_termination hq _ (Nat.le_of_lt_succ j.isLt),
    cOldG_eq hq hu (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hd,
    cOldScalar_eq (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne') hu, hβpow]
  simp only [M, Matrix.smul_apply, smul_eq_mul, block, of_apply, entry, map_mul, specialize_C]
  ring

/-- Original ₄φ₃ formula acting on the q-Krawtchouk columns,
with only the row-specific and column-specific parameter exclusions. -/
theorem original_eigen {q : ℝ} (hq : 1 < q) {u β : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    {N m : ℕ} (hm : m ≤ 2*N) (i : Fin (N+1))
    (hd : cPoch (base q) ((base q:ℂ)/u) i.val ≠ 0)
    (hden : cPoch ((q:ℂ)^2) (q/((q:ℂ)^(2*N)*u)) m ≠ 0) :
    ∑ j : Fin (N+1), originalEntry q u β N i j * cEvenCol q β N m j =
      β^(2*N) * cLambdaZero q u N * cLambdaRatio q u N m * cEvenCol q β N m i := by
  simp only [originalEntry_eq hq hu hβ i _ hd]
  exact congrFun (M_eigen hq hβ hu hm hden) i

end RamifiedSiegelSeries

end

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

end

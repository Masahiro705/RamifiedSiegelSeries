module

public import RamifiedSiegelSeries.Normalization
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Spectral products in odd degree

For degree `2*N+1` the factors of the folded product involve the powers
`q², q⁴, …, q^(2*N)`. Crossing from column `N` to column `N+1` reverses
the sign. The recurrence before division is valid even at `u = 1`.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

open Finset

/-- The polynomial spectral factor for the first `N+1` columns. -/
def oddSpectral (q u : ℂ) (N j : ℕ) : ℂ :=
  ∏ k ∈ range N, if k < N - j then
      (q ^ (2 * (k + 1)) * u - 1) / (q ^ (2 * (k + 1) + 1) - 1)
    else (q ^ (2 * (k + 1)) - u) / (q ^ (2 * (k + 1) + 1) - 1)

/-- The signed extension to the full ordered spectrum of degree `2*N+1`. -/
def oddSigned (q u : ℂ) (N j : ℕ) : ℂ :=
  if j ≤ N then oddSpectral q u N j else -oddSpectral q u N (2 * N + 1 - j)

/-- The single shifted-factorial quotient on the regular locus. -/
def oddRatio (q u : ℂ) (N j : ℕ) : ℂ :=
  (1 / u) ^ j * cPoch (q ^ 2) (u / q ^ (2 * N)) j /
    cPoch (q ^ 2) (1 / (u * q ^ (2 * N))) j

theorem oddSpectral_zero_col (q u : ℂ) (N : ℕ) :
    oddSpectral q u N 0 =
    ∏ k ∈ range N, (q ^ (2 * (k + 1)) * u - 1) / (q ^ (2 * (k + 1) + 1) - 1) := by
  refine prod_congr rfl fun k hk ↦ ite_eq_left ?_
  exact mem_range.mp hk

/-- Interchanging the two factors in any column leaves the product at
reciprocal parameters unchanged. -/
theorem oddSpectral_inversion (q u : ℂ) (N j : ℕ) (hu : u ≠ 0) :
    oddSpectral q u N j * oddSpectral q u⁻¹ N j =
      oddSpectral q u N 0 * oddSpectral q u⁻¹ N 0 := by
  rw [oddSpectral_zero_col, oddSpectral_zero_col]
  unfold oddSpectral
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro k _
  split
  · rfl
  · rw [div_mul_div_comm, div_mul_div_comm]
    congr 1
    field_simp

theorem oddSigned_inversion (q u : ℂ) (N j : ℕ) (hu : u ≠ 0) :
    oddSigned q u N j * oddSigned q u⁻¹ N j =
      oddSpectral q u N 0 * oddSpectral q u⁻¹ N 0 := by
  unfold oddSigned
  split
  · exact oddSpectral_inversion q u N j hu
  · rw [neg_mul_neg]
    exact oddSpectral_inversion q u N _ hu

private theorem oddSpectral_swap (q u : ℂ) {N j : ℕ} (hj : j < N) :
    (q ^ (2 * (N - j)) * u - 1) * oddSpectral q u N (j + 1) =
      (q ^ (2 * (N - j)) - u) * oddSpectral q u N j := by
  let k := N - (j + 1)
  let f (t r : ℕ) := if r < N - t then
      (q ^ (2 * (r + 1)) * u - 1) / (q ^ (2 * (r + 1) + 1) - 1)
    else (q ^ (2 * (r + 1)) - u) / (q ^ (2 * (r + 1) + 1) - 1)
  have hk : k ∈ range N := mem_range.mpr (by unfold k; omega)
  have hs : ∏ r ∈ (range N).erase k, f (j + 1) r = ∏ r ∈ (range N).erase k, f j r := by
    refine prod_congr rfl fun r hr ↦ ?_
    have hrk : r ≠ N - (j + 1) := (mem_erase.mp hr).1
    simp only [f, show r < N - (j + 1) ↔ r < N - j by omega]
  rw [show N - j = k + 1 by unfold k; omega]
  change (q ^ (2 * (k + 1)) * u - 1) * (∏ r ∈ range N, f (j + 1) r) =
      (q ^ (2 * (k + 1)) - u) * (∏ r ∈ range N, f j r)
  rw [← mul_prod_erase _ (f (j + 1)) hk, ← mul_prod_erase _ (f j) hk, hs]
  have hk₁ : ¬ k < N - (j + 1) := lt_irrefl _
  have hk₂ : k < N - j := by unfold k; omega
  simp only [f, ite_eq_right hk₁, ite_eq_left hk₂]
  ring

/-- Adjacent columns before division. At the central pair the cleared
identity follows from `-(u-1) = 1-u`. -/
theorem oddSigned_step {q u : ℂ} (hq : q ≠ 0) (hu : u ≠ 0) {N j : ℕ} (hj : j < 2 * N + 1) :
    u * (1 - 1 / (u * q ^ (2 * N)) * (q ^ 2) ^ j) * oddSigned q u N (j + 1) =
    (1 - u / q ^ (2 * N) * (q ^ 2) ^ j) * oddSigned q u N j := by
  unfold oddSigned
  rcases lt_trichotomy j N with h | h | h
  · have hk : q ^ (2 * N) = (q ^ 2) ^ j * q ^ (2 * (N - j)) := by
      rw [← pow_mul, ← pow_add, show 2 * j + 2 * (N - j) = 2 * N by omega]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), hk]
    field_simp
    rw [mul_comm u]
    exact oddSpectral_swap q u h
  · subst j
    rw [ite_eq_right (by omega), ite_eq_left le_rfl, show 2 * N + 1 - (N + 1) = N by omega,
      ← pow_mul]
    field_simp
    ring
  · have hk : (q ^ 2) ^ j = q ^ (2 * N) * q ^ (2 * (j - N)) := by
      rw [← pow_mul, ← pow_add, show 2 * N + 2 * (j - N) = 2 * j by omega]
    have hs := oddSpectral_swap q u (N := N) (j := 2 * N - j) (by omega)
    rw [show N - (2 * N - j) = j - N by omega, show 2 * N - j + 1 = 2 * N + 1 - j by omega] at hs
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hk, Nat.succ_sub_succ_eq_sub]
    field_simp
    rw [mul_comm u, ← neg_sub _ u, ← neg_sub _ (1 : ℂ), neg_mul, neg_mul, hs]

theorem oddSpectral_ratio_cleared {q u : ℂ} (hq : q ≠ 0) (hu : u ≠ 0) {N j : ℕ}
    (hj : j ≤ 2 * N + 1) :
    (u ^ j * cPoch (q ^ 2) (1 / (u * q ^ (2 * N))) j) * oddSigned q u N j =
    cPoch (q ^ 2) (u / q ^ (2 * N)) j * oddSpectral q u N 0 := by
  unfold cPoch
  induction j with
  | zero => simp [oddSigned]
  | succ j ih =>
    rw [pow_succ, Normalization.poch_succ, Normalization.poch_succ, mul_mul_mul_comm, mul_assoc,
      oddSigned_step hq hu hj, mul_left_comm, ih (Nat.le_of_succ_le hj)]
    ring

theorem oddSpectral_ratio {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) {N j : ℕ}
    (hj : j ≤ 2 * N + 1) (hden : cPoch ((q : ℂ) ^ 2) (1 / (u * (q : ℂ) ^ (2 * N))) j ≠ 0) :
    oddRatio q u N j * oddSpectral q u N 0 =
    if j ≤ N then oddSpectral q u N j else -oddSpectral q u N (2 * N + 1 - j) := by
  have hs := oddSpectral_ratio_cleared (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne') hu hj
  unfold oddRatio
  rw [one_div, inv_pow, inv_mul_eq_div, div_div, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero (pow_ne_zero j hu) hden), ← hs, mul_comm]
  rfl

private theorem oddSpectral_succ_succ (q u : ℂ) (N j : ℕ) :
    oddSpectral q u (N + 1) (j + 1) =
      oddSpectral q u N j * ((q ^ (2 * (N + 1)) - u) / (q ^ (2 * (N + 1) + 1) - 1)) := by
  unfold oddSpectral
  rw [prod_range_succ, Nat.succ_sub_succ_eq_sub, ite_eq_right (Nat.not_lt.mpr (Nat.sub_le N j))]

private theorem odd_nonzero {q : ℝ} (hq : 1 < q) (k : ℕ) : (q : ℂ) ^ (2 * k + 1) - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
  exact (one_lt_pow₀ hq (Nat.succ_ne_zero (2 * k))).ne'

theorem oddSpectral_at_q {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ N) :
    oddSpectral q q N j =
      ((q : ℂ) ^ (2 * N + 1 - j) - (q : ℂ) ^ j) / ((q : ℂ) ^ (2 * N + 1) - 1) := by
  induction j generalizing N with
  | zero =>
    rw [oddSpectral_zero_col, Nat.sub_zero, pow_zero, div_self (odd_nonzero hq N)]
    refine prod_eq_one fun k _ ↦ ?_
    rw [← pow_succ, div_self (odd_nonzero hq (k + 1))]
  | succ j ih =>
    cases N with
    | zero => exact absurd hj (Nat.not_succ_le_zero _)
    | succ N =>
      rw [oddSpectral_succ_succ, ih (Nat.le_of_succ_le_succ hj),
        show 2 * (N + 1) + 1 - (j + 1) = 2 * N + 1 - j + 1 by omega,
        pow_succ _ (2 * N + 1 - j), pow_succ _ j,
        show (q : ℂ) ^ (2 * (N + 1)) - q = ((q : ℂ) ^ (2 * N + 1) - 1) * q by
          rw [Nat.mul_succ, pow_succ _ (2 * N + 1)]; ring]
      field_simp [odd_nonzero hq N]

/-- At the initial parameter the signed product is the tridiagonal
eigenvalue divided by the eigenvalue on the constant column. -/
theorem oddSigned_at_q {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2 * N + 1) :
    oddSigned q q N j =
      ((q : ℂ) ^ (2 * N + 1 - j) - (q : ℂ) ^ j) / ((q : ℂ) ^ (2 * N + 1) - 1) := by
  unfold oddSigned
  split
  · exact oddSpectral_at_q hq ‹j ≤ N›
  · rw [oddSpectral_at_q hq (by omega), Nat.sub_sub_self hj, ← neg_div, neg_sub]

private theorem oddSpectral_zero_shift (q u : ℂ) (N : ℕ) :
    (1 - q ^ 2 * u) * oddSpectral q (q ^ 2 * u) N 0 =
      (1 - q ^ 2 * u * q ^ (2 * N)) * oddSpectral q u N 0 := by
  simp only [oddSpectral_zero_col]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ _ N, ← mul_assoc, ih, Nat.mul_succ, pow_add]
    ring

private theorem oddSpectral_shift_aux {q : ℂ} (hq : q ≠ 0) (u : ℂ) {N j : ℕ} (hj : j ≤ N) :
    (1 - q ^ 2 * u) * (1 - u / q ^ (2 * N)) * oddSpectral q (q ^ 2 * u) N j =
    (1 - q ^ 2 * u * q ^ (2 * (N - j))) * (1 - u / q ^ (2 * (N - j))) * oddSpectral q u N j := by
  induction j generalizing N with
  | zero => rw [Nat.sub_zero, mul_right_comm, oddSpectral_zero_shift, mul_right_comm]
  | succ j ih =>
    cases N with
    | zero => exact absurd hj (Nat.not_succ_le_zero _)
    | succ N =>
      have hstep : (1 - u / q ^ (2 * (N + 1))) * (q ^ (2 * (N + 1)) - q ^ 2 * u) =
          (1 - u / q ^ (2 * N)) * (q ^ (2 * (N + 1)) - u) := by
        rw [Nat.mul_succ, pow_add]
        field_simp
      rw [oddSpectral_succ_succ, oddSpectral_succ_succ, Nat.succ_sub_succ_eq_sub,
        ← mul_assoc, ← mul_assoc _ (oddSpectral q u _ _), ← ih (Nat.le_of_succ_le_succ hj)]
      calc
        _ = (1 - q ^ 2 * u) * oddSpectral q (q ^ 2 * u) N j *
            ((1 - u / q ^ (2 * (N + 1))) * (q ^ (2 * (N + 1)) - q ^ 2 * u)) /
            (q ^ (2 * (N + 1) + 1) - 1) := by ring
        _ = _ := by rw [hstep]; ring

theorem oddSpectral_shift {q : ℂ} (hq : q ≠ 0) (u : ℂ) {N j : ℕ} (hj : j ≤ N) :
    (1 - q ^ 2 * u) * (1 - u / q ^ (2 * N)) * oddSpectral q (q ^ 2 * u) N j =
    ((1 - q * u) ^ 2 - q * u / q ^ (2 * N + 1) * (q ^ (2 * N + 1 - j) - q ^ j) ^ 2) *
      oddSpectral q u N j := by
  rw [oddSpectral_shift_aux hq u hj]
  congr 1
  rw [show 2 * N + 1 - j = 2 * (N - j) + j + 1 by omega,
    show 2 * N = 2 * (N - j) + 2 * j by omega, pow_succ, pow_succ _ (2 * (N - j) + j),
    pow_add, pow_add, pow_mul q 2 j]
  field_simp
  ring

theorem oddSigned_shift {q : ℝ} (hq : 1 < q) (u : ℂ) {N j : ℕ} (hj : j ≤ 2 * N + 1) :
    (1 - (q : ℂ) ^ 2 * u) * (1 - u / (q : ℂ) ^ (2 * N)) *
      oddSigned q ((q : ℂ) ^ 2 * u) N j =
    ((1 - q * u) ^ 2 - q * u / (q : ℂ) ^ (2 * N + 1) *
      ((q : ℂ) ^ (2 * N + 1 - j) - (q : ℂ) ^ j) ^ 2) * oddSigned q u N j := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  unfold oddSigned
  split
  · exact oddSpectral_shift hq0 u ‹j ≤ N›
  · rw [mul_neg, oddSpectral_shift hq0 u (by omega), Nat.sub_sub_self hj,
      sub_sq_comm ((q : ℂ) ^ j), mul_neg]

/-- The common scalar for the odd block with the first input weight equal to one. -/
def oddScalar (q u : ℂ) (N : ℕ) : ℂ :=
  q ^ N * u⁻¹ ^ N * cPoch ((q ^ 2)⁻¹) (1 / q ^ 3) N /
    cPoch ((q ^ 2)⁻¹) (q ^ (2 * N - 1) / u) N

/-- Normalized eigenvalue of the first column. -/
def oddLambdaZero (q u : ℂ) (N : ℕ) : ℂ :=
  cPoch ((q ^ 2)⁻¹) ((q ^ 2)⁻¹ / u) N / cPoch (q ^ 2) (q / u) N

theorem oddScalar_reverse {q : ℂ} (hq : q ≠ 0) (u : ℂ) (N : ℕ) :
    cPoch ((q ^ 2)⁻¹) (q ^ (2 * N - 1) / u) N = cPoch (q ^ 2) (q / u) N := by
  unfold cPoch Normalization.poch
  rw [← prod_range_reflect (fun r ↦ 1 - q / u * (q ^ 2) ^ r)]
  refine prod_congr rfl ?_
  intro k hk
  rw [mem_range] at hk
  have hk' : k ≤ N - 1 := by omega
  rw [show 2 * N - 1 = 2 * (N - 1) + 1 by omega, pow_succ, pow_mul, inv_pow,
    pow_sub₀ _ (pow_ne_zero 2 hq) hk']
  ring

theorem oddSpectral_zero_scaled {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) (N : ℕ) :
    (q : ℂ) ^ N * u⁻¹ ^ N * cPoch (((q : ℂ) ^ 2)⁻¹) (1 / (q : ℂ) ^ 3) N *
      oddSpectral q u N 0 = cPoch (((q : ℂ) ^ 2)⁻¹) (((q : ℂ) ^ 2)⁻¹ / u) N := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  rw [oddSpectral_zero_col, ← mul_pow, show ((q : ℂ) * u⁻¹) ^ N =
    ∏ _k ∈ range N, ((q : ℂ) * u⁻¹) by simp]
  unfold cPoch Normalization.poch
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro k _
  rw [inv_pow, ← pow_mul]
  field_simp [odd_nonzero hq (k + 1)]
  rw [pow_succ, Nat.mul_succ, pow_add]
  ring

theorem oddScalar_spectral_zero {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) (N : ℕ) :
    oddScalar q u N * oddSpectral q u N 0 = oddLambdaZero q u N := by
  rw [oddScalar, oddScalar_reverse (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'),
    div_mul_eq_mul_div, oddSpectral_zero_scaled hq hu]
  rfl

/-- The normalized all-column formula. The regularity hypothesis is needed
only to express the signed polynomial as a quotient of shifted factorials. -/
theorem oddScalar_spectral_fold {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) {N j : ℕ}
    (hj : j ≤ 2 * N + 1) (hden : cPoch ((q : ℂ) ^ 2) (1 / (u * (q : ℂ) ^ (2 * N))) j ≠ 0) :
    oddScalar q u N * oddSigned q u N j = oddLambdaZero q u N * oddRatio q u N j := by
  rw [oddSigned, ← oddSpectral_ratio hq hu hj hden, mul_comm (oddRatio _ _ _ _),
    ← mul_assoc, oddScalar_spectral_zero hq hu]

end RamifiedSiegelSeries

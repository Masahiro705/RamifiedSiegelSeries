module

public import Mathlib.Basic.Complex.Basic
public import RamifiedSiegelSeries.Product
public import RamifiedSiegelSeries.Hyper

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

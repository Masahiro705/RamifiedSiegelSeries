module

public import RamifiedSiegelSeries.Normalization
public import Mathlib.Algebra.BigOperators.Intervals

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

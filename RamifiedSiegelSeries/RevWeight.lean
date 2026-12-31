module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Reversible weight indexed from the last coordinate -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset

def revWeight (q : ℝ) (n r : ℕ) : ℂ :=
  ∏ k ∈ range r, (((q : ℂ)^n / (q : ℂ)^k - 1) / ((q : ℂ)^n - (q : ℂ)^n / (q : ℂ)^(k+1)))

@[simp] theorem revWeight_zero (q : ℝ) (n : ℕ) : revWeight q n 0 = 1 := by
  simp [revWeight]

theorem revWeight_succ (q : ℝ) (n r : ℕ) :
    revWeight q n (r+1) = revWeight q n r *
      (((q : ℂ)^n / (q : ℂ)^r - 1) / ((q : ℂ)^n - (q : ℂ)^n / (q : ℂ)^(r+1))) :=
  prod_range_succ _ _

end RamifiedSiegelSeries

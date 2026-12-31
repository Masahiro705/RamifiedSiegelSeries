module

public import RamifiedSiegelSeries.InsertionPeakCriterion

/-!
# Recursion for the contribution of a run of equal exponents

The coefficient of order k picks k positions out of the first d. Including
the next position creates k new pairs. Their factor is absorbed by
changing the dimension parameter of the new weight from t to t+k.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset Polynomial Cancellation

def lead (p : Params) (a : ℕ → ℕ) (v : ℕ → ℂ) (e t b d k : ℕ) : ℂ :=
  correction p e k * (run (fun l ↦ factor p a v e t (b+l)) d).coeff k

theorem lead_step (p : Params) (a : ℕ → ℕ) (v : ℕ → ℂ) (e t b d k : ℕ) :
    lead p a v e t b (d+1) (k+1) =
      lead p a v e t b d (k+1) + factor p a v e (t+k) (b+d) * lead p a v e t b d k := by
  let g := fun l ↦ factor p a v e t (b+l)
  have hf : factor p a v e (t+k) (b+d) = g d * (p.q ^ e)^k := by
    simp only [g, factor, pow_add (p.q ^ e) t k]
    ring
  unfold lead
  rw [show run g (d+1) = run g d * lin (g d) from prod_range_succ _ _, lin_coeff, hf,
    correction, correction, sum_range_succ, pow_add]
  ring

@[simp] theorem lead_zero_k (p : Params) (a : ℕ → ℕ) (v : ℕ → ℂ) (e t b d : ℕ) :
    lead p a v e t b d 0 = 1 := by
  have h (u : ℕ → ℂ) (r : ℕ) : (run u r).coeff 0 = 1 := by
    induction r with
    | zero => simp [run]
    | succ r hr =>
      rw [show run u (r+1) = run u r * lin (u r) from prod_range_succ _ _, lin_zero, hr]
  rw [lead, h]
  simp [correction]

@[simp] theorem lead_zero_d (p : Params) (a : ℕ → ℕ) (v : ℕ → ℂ) (e t b k : ℕ) :
    lead p a v e t b 0 (k+1) = 0 := by
  simp [lead, run, Polynomial.coeff_one]

end RamifiedSiegelSeries.Insertion.Peak

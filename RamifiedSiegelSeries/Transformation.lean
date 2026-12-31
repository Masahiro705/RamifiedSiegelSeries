module

public import RamifiedSiegelSeries.Intertwiner
public import RamifiedSiegelSeries.OldKernel
public import RamifiedSiegelSeries.OldScalar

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

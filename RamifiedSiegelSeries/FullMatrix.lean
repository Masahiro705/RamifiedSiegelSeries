module

public import RamifiedSiegelSeries.FullWalk
public import RamifiedSiegelSeries.FullSeries
public import RamifiedSiegelSeries.RevWeight
public import RamifiedSiegelSeries.Complex

/-!
# From the reversed kernel to the full matrix

The kernel uses the distance `r = n-j` to the right endpoint. The factor
`revWeight` converts the action on the second kernel index into ordinary
matrix multiplication on the right. Only equations in rows `0 ≤ i < n`
are needed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Matrix

variable {q : ℝ} {n i j : ℕ}

private theorem rev_pow (hq : 1 < q) (hj : j ≤ n) :
    (q:ℂ)^n / (q:ℂ)^(n-j) = (q:ℂ)^j := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  rw [div_eq_iff (pow_ne_zero _ hq0), ← pow_add, Nat.add_sub_of_le hj]

/-- Balance of adjacent columns, with indices counted from the right. -/
theorem revWeight_balance (hq : 1 < q) (hj : j < n) :
    revWeight q n (n-(j+1))*((q:ℂ)^(j+1)-1) =
      revWeight q n (n-j)*((q:ℂ)^n-(q:ℂ)^j) := by
  have hu : (q:ℂ)^n-(q:ℂ)^j ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact (sub_pos.mpr (pow_lt_pow_right₀ hq hj)).ne'
  have he : n-j = n-(j+1)+1 := by omega
  rw [he, revWeight_succ, ← he, rev_pow hq (show j+1 ≤ n by omega), rev_pow hq hj.le,
    mul_assoc, div_mul_cancel₀ _ hu]

private def guardedWeight (q : ℝ) (n j : ℕ) :=
  if j ≤ n then revWeight q n (n-j) else 0

private theorem guarded_balance (hq : 1 < q) (hj : j ≤ n) :
    guardedWeight q n (j+1)*((q:ℂ)^(j+1)-1) =
      guardedWeight q n j*((q:ℂ)^n-(q:ℂ)^j) := by
  rcases hj.eq_or_lt with rfl | h
  · simp [guardedWeight]
  simpa only [guardedWeight, ite_true, h.le, show j+1 ≤ n by omega] using revWeight_balance hq h

private theorem cT_cut (q : ℝ) (f : ℕ → ℂ) (j : Fin (n+1)) :
    cT q n (fun k => f k) j = ((q:ℂ)^j.val-1)*f (j.val-1) +
      ((q:ℂ)^n-(q:ℂ)^j.val)*f (j.val+1) := by
  rw [cT_apply]
  by_cases h : j.val = n
  · simp [h]
  · simp only [min_eq_left (show j.val+1 ≤ n by omega)]

/-- Discrete Green identity for the full tridiagonal operator. -/
theorem cT_balance (hq : 1 < q) (v w : CVec n) :
    (∑ j : Fin (n+1), revWeight q n (n-j.val) * cT q n v j * w j) =
      ∑ j : Fin (n+1), revWeight q n (n-j.val) * v j * cT q n w j := by
  have rep (v : CVec n) : ∃ f : ℕ → ℂ, (fun j : Fin (n+1) => f j) = v := by
    refine ⟨fun j => v ⟨min j n, by omega⟩, ?_⟩
    funext j
    exact congrArg v (Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt)))
  obtain ⟨f, rfl⟩ := rep v
  obtain ⟨g, rfl⟩ := rep w
  let edge (j : ℕ) := guardedWeight q n j * ((q:ℂ)^j-1) * (f j*g (j-1)-f (j-1)*g j)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  trans ∑ j : Fin (n+1), (edge (j.val+1)-edge j.val)
  · refine sum_congr rfl fun j _ => ?_
    have hj := Nat.le_of_lt_succ j.isLt
    rw [cT_cut, cT_cut]
    simp only [edge, Nat.add_sub_cancel, guarded_balance hq hj]
    rw [show guardedWeight q n j = revWeight q n (n-j.val) from ite_eq_left hj]
    ring
  · rw [Fin.sum_univ_eq_sum_range (fun j => edge (j+1)-edge j), sum_range_sub]
    simp [edge, guardedWeight]

private theorem reverse_action (hq : 1 < q) (f : ℕ → ℂ) (j : Fin (n+1)) :
    cT q n (fun k => f (n-k.val)) j =
      ((q:ℂ)^n/(q:ℂ)^(n-j.val)-1)*f (n-j.val+1) +
      ((q:ℂ)^n-(q:ℂ)^n/(q:ℂ)^(n-j.val))*f (n-j.val-1) := by
  rw [cT_cut q (fun k => f (n-k)), rev_pow hq (Nat.le_of_lt_succ j.isLt),
    show n-(j.val+1) = n-j.val-1 by omega]
  by_cases h : j.val = 0
  · simp [h]
  · rw [show n-(j.val-1) = n-j.val+1 by omega]

/-- Full matrix, in forward column order and before conjugation by the row factors. -/
def fullBlock (q : ℝ) (u : ℂ) (n : ℕ) : Square n :=
  Matrix.of fun i j => revWeight q n (n-j.val) *
    Full.kernel q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n i.val (n-j.val)

theorem fullBlock_eq_walk (hq : 1 < q) (u : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) :
    (fullBlock q u n).mulVecLin =
      walk q n ((LinearMap.proj 0 : CRow n) ∘ₗ (fullBlock q u n).mulVecLin) := by
  refine walk_unique_of_rows hq ?_ (fun _ => rfl)
  intro v i hi
  let f := Full.kernel q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n
  let w : CVec n := fun j => f i (n-j.val)
  rw [cT_at q _ hi]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, fullBlock, Matrix.of_apply]
  change _ = ∑ j : Fin (n+1), revWeight q n (n-j.val) * w j * cT q n v j
  rw [← cT_balance hq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : cT q n w j = ((q:ℂ)^i-1) * f (i-1) (n-j.val) +
      ((q:ℂ)^n-(q:ℂ)^i) * f (i+1) (n-j.val) :=
    (reverse_action hq (f i) j).trans (hc i (n-j.val) hi (Nat.sub_le n _)).symm
  rw [he]
  unfold f
  ring

end RamifiedSiegelSeries

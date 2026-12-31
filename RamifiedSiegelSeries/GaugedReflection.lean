module

public import RamifiedSiegelSeries.Reflection
public import RamifiedSiegelSeries.FullDiagonal

/-! # Reflection after restoring the row factors -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Matrix

variable {q : ℝ}

theorem fullM_reflect_of (hq : 1 < q) (u β : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (i j : Fin (n+1))
    (h : n ≤ i.val+j.val) :
    β^(2*j.val) * fullM q u β n i j * (q:ℂ)^((n-1)*i.val) =
      u^((i.val+j.val-n)/2) * (q:ℂ)^((n-1)*(i.val+j.val)/2) *
        (β^(2*i.val) * fullM q u β n i.rev j.rev) := by
  simp only [fullM, of_apply]
  rw [← mul_assoc (β^_), ← mul_assoc (β^_), ← pow_add, ← pow_add,
    show 2*j.val+(n+i.val-j.val) = 2*i.val+(n+i.rev.val-j.rev.val) by
      rw [Fin.val_rev, Fin.val_rev]; omega, mul_assoc (β^_), fullBlock_reflect hq u n hc i j h]
  ring

theorem series_zero_right (q Q t : ℂ) (n i : ℕ) :
    Full.series q Q t n i 0 0 = headFactor q t i := by
  unfold Full.series
  rw [sum_eq_single 0]
  · simp [Full.term, Full.tailFactor, cPoch]
  · intro k _ hk
    have hz : cPoch (Full.b q) (Full.g q 0) k = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp [Full.g])
    simp [Full.term, hz]
  · simp

theorem fullBlock_last_of (hq : 1 < q) (u : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (j : Fin (n+1)) :
    fullBlock q u n (Fin.last n) j =
      if j.val%2 = 0 then revWeight q n (n-j.val) * (u*q/(q:ℂ)^n)^(j.val/2) *
        headFactor q (u*q/(q:ℂ)^n) (j.val/2) else 0 := by
  have he := fullBlock_reflected_entry hq u n hc 0 j.rev
  rw [Fin.rev_rev, show (0 : Fin (n+1)).rev = Fin.last n by
    apply Fin.ext; simp, show j.rev.val = n-j.val by rw [Fin.val_rev]; omega,
    Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)] at he
  rw [he]
  by_cases hj : j.val%2 = 0
  · simp [Full.kernel, hj, series_zero_right, mul_assoc]
  · simp [Full.kernel, hj]

/-- Detailed balance after restoring the row factors. -/
theorem fullM_balance_of (hq : 1 < q) (u β : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (i j : Fin (n+1)) :
    revWeight q n (n-i.val) * (β^(2*j.val) * fullM q u β n i j) =
      revWeight q n (n-j.val) * (β^(2*i.val) * fullM q u β n j i) := by
  simp only [fullM, of_apply]
  rw [← mul_assoc (β^_), ← mul_assoc (β^_), ← pow_add, ← pow_add,
    show 2*j.val+(n+i.val-j.val) = 2*i.val+(n+j.val-i.val) by omega]
  linear_combination β^(2*i.val+(n+j.val-i.val)) * fullBlock_balance hq u n hc i j

/-- In every degree only even columns contribute to the last row. The
series there reduces to its zeroth summand after point reflection. -/
theorem fullM_last_of (hq : 1 < q) (u β : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (j : Fin (n+1)) :
    fullM q u β n (Fin.last n) j =
      if j.val%2 = 0 then β^(2*n-j.val) * revWeight q n (n-j.val) *
        (u*q/(q:ℂ)^n)^(j.val/2) * headFactor q (u*q/(q:ℂ)^n) (j.val/2) else 0 := by
  simp only [fullM, of_apply, Fin.val_last, fullBlock_last_of hq u n hc, two_mul]
  split <;> ring

end RamifiedSiegelSeries

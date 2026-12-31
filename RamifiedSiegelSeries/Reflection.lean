module

public import RamifiedSiegelSeries.FullRecurrence
public import RamifiedSiegelSeries.WalkBalance
public import RamifiedSiegelSeries.WeightReflection

/-! # Point reflection of the full intertwining matrix

Symmetry of the terminating series exchanges the row and the *reversed*
column. Detailed balance then turns this exchange into reflection through
the center of the square. The one-sided formula only uses nonnegative powers.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Matrix

namespace Full

theorem kernel_swap (q Q t : ℂ) (n i r : ℕ) :
    t^(r/2) * kernel q Q t n i r = t^(i/2) * kernel q Q t n r i := by
  unfold kernel
  by_cases he : i%2 = r%2
  · rw [ite_eq_left he, ite_eq_left he.symm, he, series_swap q Q t n (i/2) (r/2)]
    ring
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he), mul_zero, mul_zero]

theorem kernel_swap_le (q Q t : ℂ) (n : ℕ) {i r : ℕ} (hr : r ≤ i) :
    kernel q Q t n i r = t^((i-r)/2) * kernel q Q t n r i := by
  unfold kernel
  by_cases he : i%2 = r%2
  · rw [ite_eq_left he, ite_eq_left he.symm, he, series_swap q Q t n (i/2) (r/2),
      show i/2 = (i-r)/2+r/2 by omega]
    rw [pow_add]
    ring
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he), mul_zero]

end Full

variable {q : ℝ}

/-- Reversing both indices in forward order gives the same kernel with its
arguments exchanged. The factor is now indexed by `j`, not `n-j`. -/
theorem fullBlock_reflected_entry (hq : 1 < q) (u : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (i j : Fin (n+1)) :
    fullBlock q u n i.rev j.rev =
      revWeight q n j * Full.kernel q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n (n-j.val) i.val := by
  have hi : i.rev.val = n-i.val := by rw [Fin.val_rev]; omega
  have hj : j.rev.val = n-j.val := by rw [Fin.val_rev]; omega
  have h := fullBlock_balance hq u n hc i.rev j.rev
  rw [hi, hj, Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt),
    Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)] at h
  apply mul_left_cancel₀ (revWeight_ne hq (Nat.le_of_lt_succ i.isLt))
  rw [h]
  simp only [fullBlock, Matrix.of_apply, hi, hj, Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)]
  ring

/-- Two-sided weighted formula, without division by the spectral parameter. -/
theorem fullBlock_reflect_weight (hq : 1 < q) (u : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (i j : Fin (n+1)) :
    (u*q/(q:ℂ)^n)^((n-j.val)/2) * revWeight q n j * fullBlock q u n i j =
      (u*q/(q:ℂ)^n)^(i.val/2) * revWeight q n (n-j.val) * fullBlock q u n i.rev j.rev := by
  rw [fullBlock_reflected_entry hq u n hc]
  simp only [fullBlock, Matrix.of_apply]
  linear_combination revWeight q n j * revWeight q n (n-j.val) *
    Full.kernel_swap q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n i.val (n-j.val)

private lemma exponents {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : n ≤ i+j) (hp : i%2 = (n-j)%2) :
    j*(n-1)+(i+j-n)/2+(n-1)*i =
      (n-1)*(i+j)/2+n*((i+j-n)/2)+n*(n-1)/2 := by
  let d := (i+j-n)/2
  have he : i+j = n+2*d := by unfold d; omega
  have ha := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have hh : (n-1)*(i+j) = n*(n-1)+2*((n-1)*d) := by rw [he]; ring
  have ht : (n-1)*(i+j)/2 = n*(n-1)/2 + (n-1)*d := by omega
  rw [ht]
  change j*(n-1)+d+(n-1)*i = n*(n-1)/2 + (n-1)*d + n*d + n*(n-1)/2
  have hb : j*(n-1)+(n-1)*i = (n-1)*(i+j) := by ring
  by_cases hn : n = 0
  · subst n
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    simp [hi0, hj0, d]
  have hd : n*d = (n-1)*d+d := by
    conv => lhs; rw [show n = n-1+1 by omega]
    ring
  omega

/-- Point reflection in the half `n ≤ i+j`. On the supported parity the
ratio, written as a Laurent monomial, is
`u^((i+j-n)/2) q^((n-1)(j-i)/2)`. The cleared identity holds also off support. -/
theorem fullBlock_reflect (hq : 1 < q) (u : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (i j : Fin (n+1))
    (h : n ≤ i.val+j.val) :
    fullBlock q u n i j * (q:ℂ)^((n-1)*i.val) =
      u^((i.val+j.val-n)/2) * (q:ℂ)^((n-1)*(i.val+j.val)/2) * fullBlock q u n i.rev j.rev := by
  rw [fullBlock_reflected_entry hq u n hc]
  simp only [fullBlock, Matrix.of_apply]
  by_cases hp : i.val%2 = (n-j.val)%2
  · have hj := Nat.le_of_lt_succ j.isLt
    have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
    rw [Full.kernel_swap_le _ _ _ n (show n-j.val ≤ i.val by omega),
      show i.val-(n-j.val) = i.val+j.val-n by omega, div_pow, mul_pow, ← pow_mul]
    have hw := revWeight_reflect hq hj
    have he := congrArg (fun k : ℕ => (q:ℂ)^k) (exponents (Nat.le_of_lt_succ i.isLt) hj h hp)
    simp only [pow_add] at he
    field_simp
    apply mul_right_cancel₀ (pow_ne_zero (n*(n-1)/2) hq0)
    linear_combination
      u^((i.val+j.val-n)/2) * Full.kernel q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n (n-j.val) i.val *
      ((q:ℂ)^((i.val+j.val-n)/2) * (q:ℂ)^((n-1)*i.val) * hw + revWeight q n j * he)
  · simp only [Full.kernel, ite_eq_right hp, ite_eq_right (Ne.symm hp), mul_zero, zero_mul]

end RamifiedSiegelSeries

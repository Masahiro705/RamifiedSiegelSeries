module

public import RamifiedSiegelSeries.RevWeight
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The ratio of opposite weights
The endpoint is a product of reversed factors. Ratios at the two ends
of any reflected pair of edges multiply to `q^(1-n)`.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset

variable {q : ℝ} {n j : ℕ}

private def ratio (q : ℝ) (n j : ℕ) : ℂ :=
  ((q:ℂ)^(n-j)-1)/((q:ℂ)^(n-j-1)*((q:ℂ)^(j+1)-1))

private lemma pow_ne (hq : 1 < q) (hj : 0 < j) : (q:ℂ)^j-1 ≠ 0 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
  exact (sub_pos.mpr (one_lt_pow₀ hq hj.ne')).ne'

private lemma factor_eq (hq : 1 < q) (hj : j < n) :
    ((q:ℂ)^n/(q:ℂ)^j-1)/((q:ℂ)^n-(q:ℂ)^n/(q:ℂ)^(j+1)) = ratio q n j := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have divpow (k : ℕ) (hk : k ≤ n) : (q:ℂ)^n/(q:ℂ)^k = (q:ℂ)^(n-k) := by
    rw [div_eq_iff (pow_ne_zero _ hq0), ← pow_add, Nat.sub_add_cancel hk]
  unfold ratio
  rw [divpow j hj.le, divpow (j+1) hj, mul_sub, ← pow_add, mul_one,
    show n-j-1+(j+1) = n by omega, Nat.sub_sub]

theorem revWeight_ne (hq : 1 < q) (hj : j ≤ n) : revWeight q n j ≠ 0 := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  refine prod_ne_zero_iff.mpr fun k hk => ?_
  have hkn := lt_of_lt_of_le (mem_range.mp hk) hj
  rw [factor_eq hq hkn]
  exact div_ne_zero (pow_ne hq (Nat.sub_pos_of_lt hkn))
    (mul_ne_zero (pow_ne_zero _ hq0) (pow_ne hq (Nat.succ_pos k)))

private lemma end_ratio (hq : 1 < q) (n : ℕ) :
    revWeight q n n * (q:ℂ)^(n*(n-1)/2) = 1 := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hp : (q:ℂ)^(n*(n-1)/2) = ∏ k ∈ range n, (q:ℂ)^(n-1-k) := by
    rw [prod_range_reflect (fun k => (q:ℂ)^k), prod_pow_eq_pow_sum, sum_range_id]
  have hn : (∏ k ∈ range n, ((q:ℂ)^(k+1)-1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => pow_ne hq (Nat.succ_pos k)
  rw [revWeight, hp, ← prod_mul_distrib]
  trans ∏ k ∈ range n, ((q:ℂ)^(n-1-k+1)-1)/((q:ℂ)^(k+1)-1)
  · refine prod_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [factor_eq hq h, ratio, show n-1-k+1 = n-k by omega,
      show n-1-k = n-k-1 by omega]
    field_simp
  · rw [prod_div_distrib, prod_range_reflect (fun k => (q:ℂ)^(k+1)-1), div_self hn]

private lemma ratio_pair (hq : 1 < q) (hj : j < n) :
    ratio q n (n-j-1)*ratio q n j * (q:ℂ)^(n-1) = 1 := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  unfold ratio
  rw [show n-(n-j-1) = j+1 by omega, Nat.add_sub_cancel, show n-j-1+1 = n-j by omega,
    show (q:ℂ)^(n-1) = (q:ℂ)^j * (q:ℂ)^(n-j-1) by rw [← pow_add]; congr 1; omega]
  have ha := pow_ne hq (Nat.succ_pos j)
  have hb := pow_ne hq (Nat.sub_pos_of_lt hj)
  generalize he : (q:ℂ)^(j+1)-1 = e at ha ⊢
  generalize hf : (q:ℂ)^(n-j)-1 = f at hb ⊢
  field_simp

/-- Opposite weights differ by the factor `q^((2j-n)(n-1)/2)`.
The cleared form uses only nonnegative exponents. -/
theorem revWeight_reflect (hq : 1 < q) (hj : j ≤ n) :
    revWeight q n (n-j) * (q:ℂ)^(n*(n-1)/2) = revWeight q n j * (q:ℂ)^(j*(n-1)) := by
  induction j with
  | zero => simpa using end_ratio hq n
  | succ j ih =>
    have hj' : j < n := hj
    have hs : revWeight q n (n-j) = revWeight q n (n-j-1)*ratio q n (n-j-1) := by
      have h := revWeight_succ q n (n-j-1)
      rw [factor_eq hq (show n-j-1 < n by omega),
        show n-j-1+1 = n-j by omega] at h
      exact h
    rw [revWeight_succ, factor_eq hq hj', Nat.succ_mul, pow_add, ← Nat.sub_sub]
    calc
      _ = revWeight q n (n-j) * (q:ℂ)^(n*(n-1)/2) * ratio q n j * (q:ℂ)^(n-1) := by
        rw [hs]
        conv => lhs; rw [← mul_one (revWeight q n (n-j-1)), ← ratio_pair hq hj']
        ring
      _ = _ := by rw [ih hj'.le]; ring

end RamifiedSiegelSeries

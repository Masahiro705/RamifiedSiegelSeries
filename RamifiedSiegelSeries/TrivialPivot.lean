module

public import RamifiedSiegelSeries.TrivialUp

/-!
# Symmetric pivot recurrence for the trivial-character coefficients

Removing the column normalization gives a triangular array with
the three contributions of a symmetric pivot, including the zero
nullity and zero rank boundaries.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji.Trivial
open Finset

variable {p : ℂ} {n i r : ℕ}

def weight (p : ℂ) (n i : ℕ) : ℂ := p^τ n * entry p 1 i n

theorem weight_diag (hp : p ≠ 0) (i : ℕ) : weight p i i = 1 := by
  rw [weight,entry_diag,one_pow]
  field_simp

theorem weight_out (p : ℂ) (hi : n < i) : weight p n i = 0 := by
  simp [weight,entry,hi.not_ge]

private def piv (p : ℂ) (n i r : ℕ) :=
  p^(r*(r+1)) * (∏ k ∈ Ioc i n, (p^k-1)) / (∏ k ∈ Ioc 0 r, (p^(2*k)-1))

private theorem piv_eq (hp : p ≠ 0) (hi : i ≤ n) (hr : (n-i)/2 = r) :
    weight p n i = piv p n i r := by
  rw [weight,entry,ite_eq_left hi,hr,one_pow,piv]
  field_simp

private theorem piv_diag (hp : p ≠ 0) (hi : i ≤ n) (hr : (n+1-i)/2 = r) :
    weight p (n+1) i - (if i = 0 then 0 else weight p n (i-1)) =
      (p^(n+1)-p^i) * piv p n i r := by
  rw [piv_eq hp (by omega) hr,piv,prod_Ioc_succ_top hi]
  cases i with
  | zero => simp only [ite_true,pow_zero,sub_zero,piv]; ring
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel,piv_eq hp (by omega) (r := r)
      (by omega),piv,← prod_Ioc_consecutive (fun k => p^k-1) (Nat.le_succ i) hi,
      Nat.Ioc_succ_singleton,prod_singleton,piv]
    ring

private theorem piv_next (hp : Good p) (n i r : ℕ) :
    (p^(2*(r+1))-1) * piv p n i (r+1) = p^(2*(r+1)) * piv p n i r := by
  have hg := sub_ne_zero.mpr (hp.2 (2*(r+1)) (by omega))
  rw [piv,piv,prod_Ioc_succ_top (Nat.zero_le r),
    show (r+1)*(r+1+1) = r*(r+1)+2*(r+1) by ring,pow_add]
  field_simp

private theorem piv_succ (p : ℂ) (hi : i ≤ n) (r : ℕ) :
    (p^(n+1)-1)*piv p n i r = piv p (n+1) i r := by
  rw [piv,piv,prod_Ioc_succ_top hi]
  ring

theorem weight_rec (hp : Good p) (n i : ℕ) :
    weight p (n+2) i = (if i = 0 then 0 else weight p (n+1) (i-1)) +
      p^(n+1)*(p-1)*weight p (n+1) i + (p^(n+1)-1)*p^(n+1)*weight p n i := by
  rcases lt_trichotomy i (n+1) with hi|hi|hi
  · rw [add_assoc,← sub_eq_iff_eq_add', mul_right_comm (p^(n+1)-1),
      mul_comm ((p^(n+1)-1) * _)]
    by_cases ho : (n+2-i)%2 = 0
    · let r := (n-i)/2
      have he : i+2*(r+1)=n+2 := by unfold r; omega
      rw [piv_diag hp.1 hi.le (r := r+1) (by omega),piv_eq hp.1 hi.le (r := r) (by omega),
        piv_eq hp.1 (by omega) (r := r) (by omega),piv_succ p (by omega),
        show p^(n+2)-p^i = p^i * (p^(2*(r+1))-1) by rw [mul_sub,← pow_add,he,mul_one],
        mul_assoc,piv_next hp,← mul_assoc,← pow_add,he,pow_succ p (n+1)]
      ring
    let r := (n-i)/2
    have he : i+2*(r+1) = n+1 := by unfold r; omega
    rw [piv_diag hp.1 hi.le (r := r+1) (by omega),piv_eq hp.1 hi.le (r := r+1) (by omega),
      piv_eq hp.1 (by omega) (r := r) (by omega),piv_succ p (by omega)]
    have hs := congrArg (fun z => p^i * z) (piv_next hp (n+1) i r)
    rw [← mul_assoc, mul_sub,← pow_add,he,mul_one,← mul_assoc,← pow_add,he] at hs
    rw [← hs,pow_succ p (n+1)]
    ring
  · subst i
    rw [add_assoc,← sub_eq_iff_eq_add',piv_diag hp.1 le_rfl (r := 0) (by omega),
      weight_diag hp.1,weight_out p (show n < n+1 by omega)]
    simp [piv,pow_succ p (n+1)]
    ring
  by_cases he : i = n+2
  · subst i
    simp [weight_diag hp.1,weight_out p (show n+1 < n+2 by omega),
      weight_out p (show n < n+2 by omega)]
  simp [weight_out p (show n+2 < i by omega),weight_out p hi,weight_out p (show n < i by omega),
    weight_out p (show n+1 < i-1 by omega),show i ≠ 0 by omega]

end RamifiedSiegelSeries.Gunji.Trivial

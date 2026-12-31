module

public import Mathlib.Tactic.LinearCombination
public import RamifiedSiegelSeries.TrivialProducts

/-! # Shifting the spectral parameter in the parity-preserving factors -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji.Trivial
open Matrix Finset

variable {q X : ℂ} {i j : ℕ}

def factor (q X : ℂ) (i j : ℕ) := b q X q⁻¹ i j

def off (q X : ℂ) (i j : ℕ) := factor q X i (j-1)*(q^j-1)

def mix (q X : ℂ) (i j : ℕ) :=
  (X-q^(i+1))⁻¹ * (factor q X i j * (X-q^(j+1)) - off q X i j)

theorem mix_apply {n : ℕ} (q X : ℂ) (i j : Fin (n+1)) :
    B q X n i j = mix q X i.val j.val := B_apply _ _ _ _

theorem factor_previous (hq : Good q) (hx : X^2 ≠ q^(i+j+1)) :
    q^i * (q^j-1) * off q X i (j-1) +
      factor q X i j * (X^2-q^i*q^j*q)*(q^j-q^i) = 0 := by
  by_cases h : i+2 ≤ j ∧ (j-i)%2 = 0
  · obtain ⟨k,hk⟩ : ∃ k, i+k=j := ⟨j-i,by omega⟩
    have h0 := hq.1
    have hg := sub_ne_zero.mpr (hq.2 k (by omega))
    have hd := sub_ne_zero.mpr hx
    have hpow : q^(i+j+1) = q^i*q^j*q := by rw [pow_succ,pow_add]
    have hdiff : q^j-q^i = q^i*(q^k-1) := by rw [← hk,pow_add]; ring
    have hv : q^(j-1)*q = q^j := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [off,factor,factor,b_step _ _ _ h,d_gap X h0 hk,f,
      show j-2+2=j by omega,show j-2+1=j-1 by omega,
      show j-1-1=j-2 by omega,← hpow,hdiff]
    field_simp
    rw [mul_comm q (q^(j-1)),hv]; ring
  have hz : (q^j-1)*off q X i (j-1) = 0 := by
    by_cases hj : j ≤ 1
    · obtain rfl|rfl : j=0 ∨ j=1 := by omega
      all_goals simp [off]
    simp [off,factor,b,show ¬(i ≤ j-1-1 ∧ (j-1-1-i)%2=0) by omega]
  rw [mul_assoc,hz,mul_zero,zero_add]
  by_cases he : i=j
  · simp [he]
  simp [factor,b,show ¬(i ≤ j ∧ (j-i)%2=0) by omega]

theorem factor_shift (hq : q ≠ 0) (X : ℂ) (i j : ℕ) :
    q^i*(q^(j+1)-1) * factor q (X/q) i j =
      q^j*(q^(i+1)-1) * factor q X (i+1) (j+1) := by
  by_cases h : i ≤ j ∧ (j-i)%2=0
  · obtain ⟨r,hr⟩ : ∃ r, i+2*r=j := ⟨(j-i)/2,by omega⟩
    have hd : denom q (X/q) (2*i+3) r = denom q X (2*(i+1)+3) r / q^(2*r) := by
      rw [pow_mul,denom,denom,show (q^2)^r = ∏ _k ∈ range r, q^2 by simp,
        ← prod_div_distrib]
      refine prod_congr rfl fun k _ => ?_
      rw [show 2*(i+1)+3+2*k = 2*i+3+2*k+2 by omega,pow_add q _ 2]
      field_simp
    have he : (q^(j+1)-1) * (∏ k ∈ Ioc i j, (q^k-1)) =
        (q^(i+1)-1) * (∏ k ∈ Ioc (i+1) (j+1), (q^k-1)) := by
      rw [mul_comm,← prod_Ioc_succ_top h.1,← prod_Ioc_consecutive
        (fun k => q^k-1) (Nat.le_succ i) (Nat.succ_le_succ h.1),
        Nat.Ioc_succ_singleton,prod_singleton]
    rw [factor,factor,b_product _ _ hq hr,b_product _ _ hq (show i+1+2*r=j+1 by omega),
      hd,div_div_eq_mul_div,show q^j = q^i*q^(2*r) by rw [← pow_add,hr]]
    simp only [div_eq_mul_inv]
    linear_combination (q^i*(-q⁻¹)^r*q^r*q^(2*r)*(denom q X (2*(i+1)+3) r)⁻¹)*he
  simp [factor,b,h]

end RamifiedSiegelSeries.Gunji.Trivial

module

public import RamifiedSiegelSeries.GunjiUpBasis

/-!
# Closed products for both triangular changes of basis

These are the quadratic cases of Gunji, arXiv:2504.17245,
Propositions 2.5 and 2.6. Powers of X are absorbed in the factors
X² − p^m. The identities of entries use totalized division, while
the inverse and eigenbasis statements require regular parameters.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Finset

variable {p : ℂ} (X χ : ℂ)

def denom (p X : ℂ) (a r : ℕ) : ℂ :=
  ∏ k ∈ range r, (X^2 - p^(a+2*k)) * (p^(2*(k+1))-1)

theorem d_gap (hp : p ≠ 0) {i j r : ℕ} (he : i+r=j) :
    d p X i - d p X j = (X^2-p^(i+j+1)) * (p^r-1) / p^j := by
  rw [d_sub hp X he,show p^(i+j+1) = p^(i+1)*p^j by rw [← pow_add]; congr 1; omega]
  field_simp

theorem b_ratio (hp : p ≠ 0) (i r : ℕ) :
    f p χ (i+2*r) / (d p X i - d p X (i+2*r+2)) =
      (-χ)*p * (∏ k ∈ Ioc (i+2*r) (i+2*r+2), (p^k-1)) /
      ((X^2 - p^(2*i+3+2*r)) * (p^(2*(r+1))-1)) := by
  rw [d_gap X hp (show i+2*(r+1) = i+2*r+2 by omega),
    show i+(i+2*r+2)+1 = 2*i+3+2*r by omega,div_div_eq_mul_div,prod_two]
  congr 1
  unfold f
  rw [pow_succ p (i+2*r+1)]
  field_simp

theorem c_ratio (hp : p ≠ 0) {i j r : ℕ} (he : i+2*(r+1)=j) :
    f p χ i / (d p X j - d p X i) =
      χ*p^(2*r+1) * (∏ k ∈ Ioc i (i+2), (p^k-1)) /
      ((X^2 - p^(i+j+1)) * (p^(2*(r+1))-1)) := by
  rw [← neg_sub, d_gap X hp he, div_neg,div_div_eq_mul_div,← neg_div,prod_two]
  congr 1
  unfold f
  rw [show p^j = p^(i+1)*p^(2*r+1) by rw [← pow_add]; congr 1; omega]
  field_simp

theorem b_product (hp : p ≠ 0) {i j r : ℕ} (he : i+2*r=j) :
    b p X χ i j =
      (-χ)^r*p^r * (∏ k ∈ Ioc i j, (p^k-1)) / denom p X (2*i+3) r := by
  subst j
  induction r with
  | zero => simp [b,denom]
  | succ r ih =>
    rw [show i+2*(r+1) = i+2*r+2 by omega,b_step p X χ (by omega),
      Nat.add_sub_cancel, ih,b_ratio X χ hp,
      ← prod_Ioc_consecutive (fun k => p^k-1) (show i ≤ i+2*r by omega)
        (show i+2*r ≤ i+2*r+2 by omega),pow_succ (-χ),pow_succ p r]
    unfold denom
    rw [prod_range_succ, div_mul_div_comm]
    congr 1
    ac_rfl

theorem denom_step (p X : ℂ) (a r : ℕ) :
    denom p X a (r+1) =
      ((X^2-p^a)*(p^(2*(r+1))-1)) * denom p X (a+2) r := by
  unfold denom
  rw [prod_mul_distrib,prod_range_succ' (fun k => X^2-p^(a+2*k)),prod_range_succ,
    prod_mul_distrib]
  simp only [mul_zero,add_zero,show ∀ k, a+2*(k+1)=a+2+2*k by intro; omega]
  ac_rfl

theorem c_product (hp : p ≠ 0) {i j r : ℕ} (he : i+2*r=j) :
    c p X χ i j =
      χ^r*p^(r^2) * (∏ k ∈ Ioc i j, (p^k-1)) / denom p X (i+j+1) r := by
  induction r generalizing i with
  | zero => subst j; simp [c,denom]
  | succ r ih =>
    rw [c_step p X χ (by omega), c_ratio X χ hp he, ih (i := i+2) (by omega),
      ← prod_Ioc_consecutive (fun k => p^k-1) (show i ≤ i+2 by omega) (show i+2 ≤ j by omega),
      show i+2+j+1 = i+j+1+2 by omega, pow_succ χ,show (r+1)^2 = r^2+(2*r+1) by ring,
      pow_add p (r^2), denom_step p X (i+j+1) r,div_mul_div_comm]
    congr 1
    ac_rfl

end RamifiedSiegelSeries.Gunji

module

public import RamifiedSiegelSeries.Normalization
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Two terminating q-Chu–Vandermonde sums

We use the two Pascal recurrences for the coefficients of a finite
q-product. Only the terminating denominators through h are required.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.ChuVandermonde
open Finset Normalization

variable {Q a c : ℂ} {h k : ℕ}

private theorem first (Q x : ℂ) (k : ℕ) :
    cPoch Q x (k+1) = (1-x) * cPoch Q (x*Q) k := by
  unfold cPoch Normalization.poch
  rw [prod_range_succ', pow_zero, mul_one, mul_comm (1-x)]
  simp_rw [pow_succ', ← mul_assoc]

private theorem lower (hc : cPoch Q c h ≠ 0) (hk : k ≤ h) : cPoch Q c k ≠ 0 :=
  prod_ne_zero_iff.mpr fun j hj =>
    prod_ne_zero_iff.mp hc j (range_mono hk hj)

private def d (Q : ℂ) (h k : ℕ) : ℂ :=
  cPoch Q (Q^h)⁻¹ k / cPoch Q Q k

/-- The terminating ₂φ₁ with upper parameters Q^(-h), a and lower parameter c. -/
def phi (Q a c z : ℂ) (h : ℕ) : ℂ :=
  ∑ k ∈ range (h+1), cPoch Q (Q^h)⁻¹ k / cPoch Q Q k *
    (cPoch Q a k / cPoch Q c k) * z ^ k

private theorem pascal (hq : Q ≠ 0) (hp : cPoch Q Q (k+1) ≠ 0) (r b : ℂ)
    (hr : r^(k+1) * (1-(Q^(h+1))⁻¹) =
      1 - (Q^h)⁻¹ * Q^k - b * (1-Q^(k+1))) :
    d Q (h+1) (k+1) * r^(k+1) = d Q h (k+1) - b * d Q h k := by
  have hq' : (Q^(h+1))⁻¹ * Q = (Q^h)⁻¹ := by rw [pow_succ]; field_simp
  have he : cPoch Q Q (k+1) = cPoch Q Q k * (1-Q^(k+1)) := by
    rw [cPoch, Normalization.poch_succ, pow_succ']
  have hn := lower hp (Nat.le_succ _)
  apply mul_right_cancel₀ hp
  unfold d
  rw [mul_right_comm, div_mul_cancel₀ _ hp, sub_mul, div_mul_cancel₀ _ hp, mul_assoc b,
    he, ← mul_assoc (_ / _), div_mul_cancel₀ _ hn, first, hq']
  unfold cPoch
  rw [Normalization.poch_succ]
  linear_combination (Normalization.poch Q (Q^h)⁻¹ k) * hr

private theorem shift (hq : Q ≠ 0) (hp : cPoch Q Q (h+1) ≠ 0) (a c z r b : ℂ)
    (hr : ∀ k : ℕ, r^(k+1) * (1-(Q^(h+1))⁻¹) =
      1 - (Q^h)⁻¹ * Q^k - b * (1-Q^(k+1))) :
    phi Q a c (r*z) (h+1) = phi Q a c z h -
      b * z * ((1-a)/(1-c)) * phi Q (a*Q) (c*Q) z h := by
  let T := fun (h k : ℕ) => d Q h k * (cPoch Q a k / cPoch Q c k)
  have hs (k : ℕ) (hk : k ∈ range (h+1)) :
      T (h+1) (k+1) * (r*z)^(k+1) =
      T h (k+1) * z^(k+1) - b*z*((1-a)/(1-c)) *
        (d Q h k * (cPoch Q (a*Q) k / cPoch Q (c*Q) k) * z^k) := by
    dsimp only [T]
    rw [mul_pow, ← mul_assoc, mul_right_comm (d _ _ _),
      pascal hq (lower hp (mem_range.mp hk)) r b (hr k), first Q a, first Q c,
      mul_div_mul_comm, pow_succ z]
    ring
  have h0 (h : ℕ) : T h 0 = 1 := by simp [T,d,cPoch]
  have ht : T h (h+1) = 0 := by
    simp [T,d,cPoch,Normalization.poch_succ,inv_mul_cancel₀ (pow_ne_zero h hq)]
  change (∑ k ∈ range (h+1+1), T (h+1) k * (r*z)^k) =
    (∑ k ∈ range (h+1), T h k * z^k) - _ * _
  have hv : (∑ k ∈ range (h+1), T h (k+1) * z^(k+1)) +
      T (h+1) 0 * (r*z)^0 = ∑ k ∈ range (h+1), T h k * z^k := by
    calc
      _ = ∑ k ∈ range (h+1+1), T h k * z^k := by
        rw [sum_range_succ' (fun k => T h k * z^k), h0, h0, pow_zero, pow_zero]
      _ = _ := by rw [sum_range_succ, ht, zero_mul, add_zero]
  rw [sum_range_succ', sum_congr rfl hs, sum_sub_distrib, ← mul_sum, sub_add_eq_add_sub, hv]
  rfl

/-- Lemma 3.1, both special values in (3.3). -/
theorem chu_vandermonde (hq : Q ≠ 0) (ha : a ≠ 0)
    (hp : cPoch Q Q h ≠ 0) (hc : cPoch Q c h ≠ 0) :
    phi Q a c Q h = a^h * cPoch Q (c/a) h / cPoch Q c h ∧
    phi Q a c (c*Q^h/a) h = cPoch Q (c/a) h / cPoch Q c h := by
  induction h generalizing a c with
  | zero => simp [phi, cPoch]
  | succ h ih =>
    have hp' := lower hp (Nat.le_succ h)
    have hr := lower hc (Nat.le_succ h)
    obtain ⟨ih1,ih2⟩ := ih ha hp' hr
    have he := hc
    rw [first] at he
    have h0 := left_ne_zero_of_mul he
    have hc' := right_ne_zero_of_mul he
    obtain ⟨ih3,ih4⟩ := ih (mul_ne_zero ha hq) hp' hc'
    rw [mul_div_mul_right c a hq] at ih3 ih4
    rw [show c*Q*Q^h/(a*Q)=c*Q^h/a by field_simp] at ih4
    have pe (x : ℂ) : cPoch Q x (h+1) = cPoch Q x h * (1-x*Q^h) :=
      Normalization.poch_succ _ _ _
    constructor
    · have h1 := shift hq hp a c Q 1 (Q^(h+1))⁻¹ (fun k => by
        rw [one_pow,pow_succ Q h,pow_succ Q k]
        field_simp
        ring)
      rw [one_mul, ih1, ih3] at h1
      rw [h1]
      apply (eq_div_iff hc).mpr
      rw [sub_mul, pe (c/a)]
      conv_lhs => lhs; rw [pe c]
      conv_lhs => rhs; rw [first Q c]
      rw [pow_succ Q h,mul_pow,pow_succ a]
      field_simp
      ring
    · have h2 := shift hq hp a c (c*Q^h/a) Q 1 (fun k => by
        rw [pow_succ Q h,pow_succ Q k]
        field_simp
        ring)
      rw [show Q*(c*Q^h/a)=c*Q^(h+1)/a by rw [pow_succ]; ring, ih2, ih4] at h2
      rw [h2]
      apply (eq_div_iff hc).mpr
      rw [sub_mul, pe (c/a)]
      conv_lhs => lhs; rw [pe c]
      conv_lhs => rhs; rw [first Q c]
      field_simp
      ring

end RamifiedSiegelSeries.ChuVandermonde

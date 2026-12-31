module

public import RamifiedSiegelSeries.Normalization
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A denominator-cleared q-Pfaff–Saalschütz summation

Write u d = b c. In the terminating sum multiply through by the two
lower shifted factorials, writing the second tail in reverse order.
This permits induction even if some of their factors vanish.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Pfaff
open Finset Normalization

variable {Q : ℂ} {n k : ℕ}

private theorem first (Q x : ℂ) (k : ℕ) :
    cPoch Q x (k+1) = (1-x) * cPoch Q (x*Q) k := by
  unfold cPoch Normalization.poch
  rw [prod_range_succ', pow_zero, mul_one, mul_comm (1-x)]
  simp_rw [pow_succ', ← mul_assoc]

private theorem lower (hp : cPoch Q Q n ≠ 0) (hk : k ≤ n) : cPoch Q Q k ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi => prod_ne_zero_iff.mp hp i (range_mono hk hi)

/-- The two numerator parameters b,c and lower pair d,u Q^(1−n). -/
def term (Q b c d u : ℂ) (n k : ℕ) : ℂ :=
  cPoch Q (Q^n)⁻¹ k / cPoch Q Q k * Q^k * cPoch Q b k * cPoch Q c k *
    cPoch Q (d*Q^k) (n-k) * cPoch Q⁻¹ u (n-k)

def total (Q b c d u : ℂ) (n : ℕ) := ∑ k ∈ range (n+1), term Q b c d u n k

private theorem tails (hq : Q ≠ 0) (hk : k ≤ n) (d u : ℂ) :
    (Q-(Q^n)⁻¹) * cPoch Q (d*Q^(k+1)) (n-k) * cPoch Q⁻¹ u (n-k) =
      Q * (1-(Q^n)⁻¹*Q^k) * (1-u*(Q^n)⁻¹) * (1-d*Q^n) *
        cPoch Q (d*Q^(k+1)) (n-(k+1)) * cPoch Q⁻¹ u (n-(k+1)) -
      (Q^n)⁻¹ * (1-Q^(k+1)) * cPoch Q (d*Q^(k+1)) (n-k) * cPoch Q⁻¹ (u*Q) (n-k) := by
  rcases eq_or_lt_of_le hk with rfl|h
  · simp [cPoch,inv_mul_cancel₀ (pow_ne_zero k hq),pow_succ]
    field_simp
    ring
  have he : n-k = n-(k+1)+1 := by omega
  have hd : d*Q^(k+1) * Q^(n-(k+1)) = d*Q^n := by
    rw [mul_assoc,← pow_add, Nat.add_sub_of_le h]
  have hu : (Q⁻¹)^(n-(k+1)) = (Q^n)⁻¹*Q^k*Q := by
    rw [inv_pow,mul_assoc,← pow_succ,← div_eq_inv_mul,eq_div_iff (pow_ne_zero _ hq)]
    rw [show Q^n = Q^(k+1)*Q^(n-(k+1)) by rw [← pow_add,Nat.add_sub_of_le h],
      mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq),mul_one]
  rw [he,first Q⁻¹ (u*Q),mul_inv_cancel_right₀ hq]
  unfold cPoch
  rw [Normalization.poch_succ Q,Normalization.poch_succ Q⁻¹ u,hd,hu,pow_succ Q k]
  ring

private theorem shift (hq : Q ≠ 0) (hp : cPoch Q Q (n+1) ≠ 0) (hk : k ≤ n) (b c d u : ℂ) :
    term Q b c d u (n+1) (k+1) =
    (1-u*(Q^n)⁻¹) * (1-d*Q^n) * term Q b c d u n (k+1) -
      (Q^n)⁻¹ * (1-b) * (1-c) * term Q (b*Q) (c*Q) (d*Q) (u*Q) n k := by
  have hn := lower hp (Nat.succ_le_succ hk)
  have hp' := lower hn (Nat.le_succ k)
  have hr : (Q^(n+1))⁻¹*Q = (Q^n)⁻¹ := by rw [pow_succ]; field_simp
  have hs : (1-(Q^(n+1))⁻¹)*Q = Q-(Q^n)⁻¹ := by rw [sub_mul,hr,one_mul]
  have hz : cPoch Q Q (k+1) = cPoch Q Q k * (1-Q^(k+1)) := by
    rw [cPoch,Normalization.poch_succ,pow_succ']
  have h' := tails hq hk d u
  unfold term
  rw [Nat.add_sub_add_right,first Q (Q^(n+1))⁻¹,hr,first Q b,first Q c,
    show d*Q*Q^k = d*Q^(k+1) by rw [mul_assoc,pow_succ']]
  have hpw : cPoch Q (Q^n)⁻¹ (k+1) = cPoch Q (Q^n)⁻¹ k * (1-(Q^n)⁻¹*Q^k) :=
    Normalization.poch_succ _ _ _
  have he : (cPoch Q Q k)⁻¹ = (1-Q^(k+1)) / cPoch Q Q (k+1) := by
    apply (eq_div_iff hn).mpr
    rw [hz,inv_mul_cancel_left₀ hp']
  rw [hpw,div_eq_mul_inv (cPoch Q (Q^n)⁻¹ k) (cPoch Q Q k),he]
  let M := cPoch Q (Q^n)⁻¹ k / cPoch Q Q (k+1) * Q^k *
    ((1-b) * cPoch Q (b*Q) k) * ((1-c) * cPoch Q (c*Q) k)
  trans M * ((Q-(Q^n)⁻¹) * cPoch Q (d*Q^(k+1)) (n-k) * cPoch Q⁻¹ u (n-k))
  · rw [←hs,pow_succ Q k]
    unfold M
    ring
  rw [h',pow_succ Q k]
  unfold M
  ring

private theorem recursion (hq : Q ≠ 0) (hp : cPoch Q Q (n+1) ≠ 0) (b c d u : ℂ) :
    total Q b c d u (n+1) =
      (1-u*(Q^n)⁻¹)*(1-d*Q^n)*total Q b c d u n -
      (Q^n)⁻¹*(1-b)*(1-c)*total Q (b*Q) (c*Q) (d*Q) (u*Q) n := by
  have h0 : term Q b c d u (n+1) 0 =
      (1-u*(Q^n)⁻¹)*(1-d*Q^n)*term Q b c d u n 0 := by
    simp only [term,cPoch,Normalization.poch_zero,div_one,pow_zero,mul_one,one_mul,
      Nat.sub_zero,Normalization.poch_succ,inv_pow]
    ring
  have hz : term Q b c d u n (n+1) = 0 := by
    rw [term,cPoch,Normalization.poch_succ,inv_mul_cancel₀ (pow_ne_zero n hq)]
    simp
  have hs : (∑ k ∈ range (n+1), term Q b c d u n (k+1)) + term Q b c d u n 0 =
      total Q b c d u n := by
    rw [←sum_range_succ' (term Q b c d u n),sum_range_succ,hz,add_zero]; rfl
  unfold total
  rw [sum_range_succ',sum_congr rfl (fun i hi => shift hq hp
    (Nat.le_of_lt_succ (mem_range.mp hi)) b c d u),sum_sub_distrib,←mul_sum,←mul_sum,h0]
  unfold total at hs
  rw [←hs]
  ring

/-- Equation (3.6) after clearing the lower pair of shifted factorials.
The resulting identity also holds on the singular loci of the pair. -/
theorem cleared (hq : Q ≠ 0) (hp : cPoch Q Q n ≠ 0) (b c d u : ℂ) (hu : d*u=b*c) :
    total Q b c d u n = ∏ j ∈ range n, (b+c-d*Q^j-u*(Q^j)⁻¹) := by
  induction n generalizing b c d u with
  | zero => simp [total,term,cPoch]
  | succ n ih =>
    have hpn := lower hp (Nat.le_succ _)
    have hm : (d*Q)*(u*Q)=(b*Q)*(c*Q) := by rw [mul_mul_mul_comm d,hu,mul_mul_mul_comm b]
    have hprod : (∏ j ∈ range n, (b*Q+c*Q-d*Q*Q^j-u*Q*(Q^j)⁻¹)) =
        Q^n * ∏ j ∈ range n, (b+c-d*Q^j-u*(Q^j)⁻¹) := by
      rw [show Q^n = ∏ _ ∈ range n, Q by simp,←prod_mul_distrib]
      exact prod_congr rfl fun _ _ => by ring
    have he : (1-u*(Q^n)⁻¹)*(1-d*Q^n) - (1-b)*(1-c) = b+c-d*Q^n-u*(Q^n)⁻¹ := by
      have h' : (u*(Q^n)⁻¹)*(d*Q^n) = b*c := by
        rw [mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero n hq),mul_one,mul_comm,hu]
      linear_combination h'
    rw [recursion hq hp,ih hpn _ _ _ _ hu,ih hpn _ _ _ _ hm,hprod,
      prod_range_succ (fun j => b+c-d*Q^j-u*(Q^j)⁻¹),←he]
    rw [show ∀ R : ℂ, (Q^n)⁻¹*(1-b)*(1-c)*(Q^n*R) = (1-b)*(1-c)*R from fun R => by
      field_simp]
    ring

end RamifiedSiegelSeries.Pfaff

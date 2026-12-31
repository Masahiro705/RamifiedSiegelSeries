module

public import RamifiedSiegelSeries.Pfaff
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The terminating q-Pfaff–Saalschütz quotient

Reversing the second lower product changes the tail starting at k into
a shifted factorial of length n − k with base Q⁻¹. The same factor
converts the cleared product on the right to its usual quotient.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Pfaff
open Finset

variable {Q b c d : ℂ} {n k : ℕ}

private theorem decompose (Q x : ℂ) (hk : k ≤ n) :
    cPoch Q x n = cPoch Q x k * cPoch Q (x*Q^k) (n-k) := by
  unfold cPoch Normalization.poch
  rw [← Nat.add_sub_of_le hk, prod_range_add, Nat.add_sub_cancel_left]
  simp_rw [pow_add, ← mul_assoc]

private theorem reverse_tail (hq : Q ≠ 0) (u : ℂ) (n k : ℕ) :
    cPoch Q (u*Q/Q^n * Q^k) (n-k) = cPoch Q⁻¹ u (n-k) := by
  unfold cPoch Normalization.poch
  rw [← prod_range_reflect (fun j => 1-u*Q/Q^n * Q^k * Q^j) (n-k)]
  refine prod_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have he : Q*Q^k * Q^(n-k-1-j) * Q^j = Q^n := by
    rw [← pow_succ', ← pow_add, ← pow_add, show k+1+(n-k-1-j)+j = n by omega]
  rw [inv_pow]
  congr 1
  field_simp
  rw [← he]
  ring

private theorem reverse_factors (hq : Q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (n : ℕ) :
    cPoch Q⁻¹ (b*c/d) n =
    (∏ j ∈ range n, -(b*c/d)*(Q^j)⁻¹) * cPoch Q (d/(b*c)) n := by
  unfold cPoch Normalization.poch
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [inv_pow]
  field_simp
  ring

/-- Corollary 3.3, formula (3.6). The lower argument b c Q^(1−n)/d
is expressed with natural powers, also for n = 0. -/
theorem q_Pfaff_Saalschutz
    (hq : Q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hp : cPoch Q Q n ≠ 0) (h₁ : cPoch Q d n ≠ 0)
    (h₂ : cPoch Q (d/(b*c)) n ≠ 0) :
    (∑ k ∈ range (n+1), Q^k * cPoch Q (Q^n)⁻¹ k * cPoch Q b k * cPoch Q c k /
      (cPoch Q Q k * cPoch Q d k * cPoch Q (b*c/d*Q/Q^n) k)) =
    cPoch Q (d/b) n * cPoch Q (d/c) n / (cPoch Q d n * cPoch Q (d/(b*c)) n) := by
  let u := b*c/d
  let e := u*Q/Q^n
  let R := ∏ j ∈ range n, -u*(Q^j)⁻¹
  have hR : R ≠ 0 := prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hb hc) hd)) (inv_ne_zero (pow_ne_zero _ hq))
  have hre : cPoch Q e n = cPoch Q⁻¹ u n := by
    simpa [e] using reverse_tail hq u n 0
  have hf : cPoch Q e n = R * cPoch Q (d/(b*c)) n :=
    hre.trans (reverse_factors hq hb hc hd n)
  have he : cPoch Q e n ≠ 0 := hf.symm ▸ mul_ne_zero hR h₂
  apply mul_right_cancel₀ (mul_ne_zero h₁ he)
  rw [sum_mul]
  trans total Q b c d u n
  · refine sum_congr rfl fun k hk => ?_
    have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have hl := decompose Q d h
    have hr := decompose Q e h
    rw [show e = u*Q/Q^n from rfl,reverse_tail hq] at hr
    have hdk := left_ne_zero_of_mul (hl ▸ h₁ : cPoch Q d k * cPoch Q (d*Q^k) (n-k) ≠ 0)
    have hek := left_ne_zero_of_mul (hr ▸ he : cPoch Q (u*Q/Q^n) k * cPoch Q⁻¹ u (n-k) ≠ 0)
    rw [hl, hr, term]
    have alg (a b c d i j l p q : ℂ) (hl : l ≠ 0) (hj : j ≠ 0) :
        a * b * c * d / (i * j * l) * (j * p * (l * q)) = b / i * a * c * d * p * q := by
      field_simp
    exact alg _ _ _ _ _ _ _ _ _ hek hdk
  · rw [cleared hq hp b c d u (by dsimp [u]; field_simp), hf]
    trans R * (cPoch Q (d/b) n * cPoch Q (d/c) n)
    · unfold R cPoch Normalization.poch
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      dsimp only [u]
      field_simp
      ring
    · field_simp

end RamifiedSiegelSeries.Pfaff

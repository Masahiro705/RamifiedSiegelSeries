module

public import RamifiedSiegelSeries.TrivialBasis

/-!
# Product formulas in the trivial-character case

Explicit even and odd gaps for both changes of coordinates in §2.2
of Gunji, arXiv:2504.17245. The formulas use X = p^s and have
their powers of X cleared.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji.Trivial
open Matrix Finset

variable (p X : ℂ) {n : ℕ}

theorem B_apply (i j : Fin (n+1)) :
    B p X n i j = (X-p^(i.val+1))⁻¹ *
      (b p X p⁻¹ i.val j.val * (X-p^(j.val+1)) -
        b p X p⁻¹ i.val (j.val-1) * (p^j.val-1)) := by
  rw [B,mul_assoc,diagonal_mul,J,Gunji.B,mul_sub,Matrix.sub_apply,mul_diagonal,jump_right]
  rfl

theorem C_apply (i j : Fin (n+1)) :
    C p X n i j = ((X-p^i.val)*c p X p i.val j.val +
      (p^(i.val+1)-1)*c p X p (i.val+1) j.val) * (X-p^j.val)⁻¹ := by
  rw [C,mul_diagonal,J',Gunji.C,add_mul,Matrix.add_apply,diagonal_mul,
    jump_left p _ (fun i j h => by simp [c,show ¬i ≤ j by omega])]
  rfl

theorem B_upper : Upper (B p X n) := by
  intro i j hij
  rw [B_apply]
  simp [b,show ¬i.val ≤ j.val by omega,show ¬i.val ≤ j.val-1 by omega]

theorem C_upper : Upper (C p X n) := by
  intro i j hij
  rw [C_apply]
  simp [c,show ¬i.val ≤ j.val by omega,show ¬i.val+1 ≤ j.val by omega]

variable {p} {i j : Fin (n+1)} {r : ℕ}

private theorem b_even (hp : p ≠ 0) {i j : ℕ} (he : i+2*r=j) :
    b p X p⁻¹ i j = (-1)^r*(∏ k ∈ Ioc i j, (p^k-1)) / denom p X (2*i+3) r := by
  rw [b_product X _ hp he,← mul_pow,neg_mul,inv_mul_cancel₀ hp]

theorem B_even (hp : p ≠ 0) (he : i.val+2*r=j.val) :
    B p X n i j =
      (-1)^r * (X-p^(j.val+1)) * (∏ k ∈ Ioc i.val j.val, (p^k-1)) /
        ((X-p^(i.val+1))*denom p X (2*i.val+3) r) := by
  have hz : b p X p⁻¹ i.val (j.val-1) * (p^j.val-1) = 0 := by
    by_cases hj : j.val = 0
    · simp [hj]
    rw [b,ite_eq_right (by omega),zero_mul]
  rw [B_apply,b_even X hp he,hz,sub_zero,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem B_odd (hp : p ≠ 0) (he : i.val+2*r+1=j.val) :
    B p X n i j =
      (-1)^(r+1) * (∏ k ∈ Ioc i.val j.val, (p^k-1)) /
        ((X-p^(i.val+1))*denom p X (2*i.val+3) r) := by
  have h : ∏ k ∈ Ioc i.val j.val, (p^k-1) =
      (∏ k ∈ Ioc i.val (j.val-1), (p^k-1)) * (p^j.val-1) := by
    rw [← he,Nat.add_sub_cancel,
      ← prod_Ioc_consecutive (fun k => p^k-1) (show i.val ≤ i.val+2*r by omega)
        (Nat.le_succ _),Nat.Ioc_succ_singleton,prod_singleton]
  rw [B_apply,b_even X hp (show i.val+2*r=j.val-1 by omega),b,ite_eq_right (by omega),
    h,pow_succ (-1 : ℂ),div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem C_even (hp : p ≠ 0) (he : i.val+2*r=j.val) :
    C p X n i j =
      p^(r*(r+1)) * (X-p^i.val) * (∏ k ∈ Ioc i.val j.val, (p^k-1)) /
        ((X-p^j.val)*denom p X (i.val+j.val+1) r) := by
  rw [C_apply,c_product X _ hp he,c,ite_eq_right (by omega),
    show r*(r+1) = r^2+r by ring,pow_add,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem C_odd (hp : p ≠ 0) (he : i.val+2*r+1=j.val) :
    C p X n i j =
      p^(r*(r+1)) * (∏ k ∈ Ioc i.val j.val, (p^k-1)) /
        ((X-p^j.val)*denom p X (i.val+j.val+2) r) := by
  rw [C_apply,c_product X _ hp (show i.val+1+2*r=j.val by omega),c,ite_eq_right (by omega),
    show r*(r+1) = r^2+r by ring,pow_add,div_eq_mul_inv,div_eq_mul_inv,mul_inv,
    show i.val+1+j.val+1 = i.val+j.val+2 by omega,
    ← prod_Ioc_consecutive (fun k => p^k-1) (Nat.le_succ i.val)
      (show i.val+1 ≤ j.val by omega), Nat.Ioc_succ_singleton,prod_singleton]
  ring

end RamifiedSiegelSeries.Gunji.Trivial

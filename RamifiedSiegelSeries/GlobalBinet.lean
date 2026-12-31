module

public import RamifiedSiegelSeries.GlobalPluckerMinor
public import Mathlib.Data.Fintype.Perm

/-!
# Cauchy–Binet with ordered columns

Taking all functions as column choices includes repeated columns.
Their determinants vanish, and each distinct choice occurs with all
orderings. The result holds for two rectangular matrices over any
commutative ring.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Equiv Finset

variable {R : Type*} [CommRing R] {n : ℕ} {ι : Type*} [Fintype ι]

private theorem contraction (A B : Matrix (Fin n) ι R) :
    (∑ j : Fin n → ι, (A.submatrix id j).det * ∏ k, B k (j k)) = (A * Bᵀ).det :=
  (det_minor_mul A Bᵀ id).symm

private theorem signed_contraction (A B : Matrix (Fin n) ι R) (σ : Perm (Fin n)) :
    (∑ j : Fin n → ι, (A.submatrix id j).det *
      (((σ.sign : ℤ) : R) * ∏ k, B k (j (σ k)))) = (A * Bᵀ).det := by
  rw [← contraction A B]
  let e := Equiv.arrowCongr σ.symm (Equiv.refl ι)
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  rw [← mul_assoc,mul_comm _ ((σ.sign : ℤ) : R),← det_permute']
  rfl

theorem binet_pair (A B : Matrix (Fin n) ι R) :
    (∑ j : Fin n → ι, (A.submatrix id j).det * (B.submatrix id j).det) =
      (Nat.factorial n : R) * (A * Bᵀ).det := by
  have h (j : Fin n → ι) : (B.submatrix id j).det =
      ∑ σ : Perm (Fin n), ((σ.sign : ℤ) : R) * ∏ k, B k (j (σ k)) := by
    rw [← det_transpose,det_apply']
    rfl
  simp_rw [h,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [signed_contraction]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem binet (A : Matrix (Fin n) ι ℝ) :
    (∑ j : Fin n → ι, (A.submatrix id j).det ^ 2) =
      (Nat.factorial n : ℝ) * (A * Aᵀ).det := by
  simpa only [sq] using binet_pair A A

end RamifiedSiegelSeries.Spherical

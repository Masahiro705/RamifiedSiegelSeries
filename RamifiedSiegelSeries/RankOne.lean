module

public import RamifiedSiegelSeries.FiniteSum
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.Ring

/-!
# Rank-one changes of variables in finite Siegel sums

No inverse of two is used. The linear displacement depends on the polar
matrix `C + Cᵀ`, while the quadratic remainder involves `quad C v` itself.
These statements are valid over every commutative ring.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Add `z v` to the j-th column of the identity. -/
def update (z : R) (v : Fin n → R) (j : Fin n) : Matrix (Fin n) (Fin n) R :=
  1 + z • vecMulVec v (Pi.single j 1)

/-- Nilpotence of z makes this rank-one perturbation invertible. -/
theorem update_isUnit {z : R} (hz : IsNilpotent z) (v : Fin n → R) (j : Fin n) :
    IsUnit (update z v j) := by
  apply IsNilpotent.isUnit_one_add
  obtain ⟨k, hk⟩ := hz
  exact ⟨k, by rw [smul_pow, hk, zero_smul]⟩

theorem update_dvd (z : R) (v : Fin n → R) (j k l : Fin n) :
    z ∣ update z v j k l - (1 : Matrix (Fin n) (Fin n) R) k l := by
  rw [update, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

private theorem pair_add_right (C S T : Matrix (Fin n) (Fin n) R) :
    pair C (S+T) = pair C S + pair C T := by
  simp only [pair, Matrix.add_apply, mul_add, sum_add_distrib]

private theorem pair_smul_right (C S : Matrix (Fin n) (Fin n) R) (z : R) :
    pair C (z • S) = z * pair C S := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm z]

theorem pair_vecMulVec (C : Matrix (Fin n) (Fin n) R) (v w : Fin n → R) :
    pair C (vecMulVec v w) = v ⬝ᵥ (C *ᵥ w) := by
  simp only [pair, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem polar_dot (C : Matrix (Fin n) (Fin n) R) (v w : Fin n → R)
    (i : Fin n) (d : R) (hv : (C+Cᵀ) *ᵥ v = d • Pi.single i 1) :
    v ⬝ᵥ (C *ᵥ w) + w ⬝ᵥ (C *ᵥ v) = d*w i := by
  have h := congrArg (fun u => w ⬝ᵥ u) hv
  simp only [add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_smul, smul_eq_mul,
    dotProduct_single_one] at h
  rw [dotProduct_mulVec, dotProduct_comm (v ᵥ* C), add_comm]
  exact h

/-- Polarization at the same vector. This gives divisibility information
even when two is a zero divisor. -/
theorem double_quad (C : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (i : Fin n) (d : R) (hv : (C+Cᵀ) *ᵥ v = d • Pi.single i 1) :
    2*quad C v = d*v i := by
  rw [two_mul]
  exact polar_dot C v v i d hv

/-- Exact change of the phase, including the second-order remainder. -/
theorem phase (C : Matrix (Fin n) (Fin n) R) (S : Sym n R) (v : Fin n → R)
    (i j : Fin n) (z d : R) (hv : (C+Cᵀ) *ᵥ v = d • Pi.single i 1) :
    pair C (update z v j * S.val * (update z v j)ᵀ) =
      pair C S.val + z*d*S.val i j + z^2*S.val j j*quad C v := by
  have he : S.val.row j = S.val.col j := funext (fun k => S.property.apply k j)
  rw [update, transpose_add, transpose_one, transpose_smul, transpose_vecMulVec,
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, single_one_vecMul,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, mul_vecMulVec, mulVec_single_one, vecMulVec_mul_vecMulVec,
    dotProduct_single_one, vecMulVec_smul, he]
  simp only [pair_add_right, pair_smul_right, pair_vecMulVec, quad, Matrix.col_apply]
  have h := polar_dot C v (S.val.col j) i d hv
  rw [Matrix.col_apply] at h
  rw [mul_assoc z d, ← h]
  ring

end RamifiedSiegelSeries.Local

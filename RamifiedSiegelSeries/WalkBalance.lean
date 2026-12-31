module

public import RamifiedSiegelSeries.FullMatrix

/-! # Reversibility of the full commutant

The form is bilinear, with no conjugation of the spectral parameter.
Each operator polynomial in the tridiagonal walk is self-adjoint for this
form. Cyclicity then proves the same fact for any commuting completion.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Matrix

variable {q : ℝ} {n : ℕ}

def revPair (q : ℝ) (n : ℕ) : CVec n →ₗ[ℂ] CVec n →ₗ[ℂ] ℂ :=
  ∑ j : Fin (n+1), revWeight q n (n-j.val) •
    (LinearMap.proj j : CRow n).smulRight (LinearMap.proj j : CRow n)

theorem revPair_apply (q : ℝ) (v w : CVec n) :
    revPair q n v w = ∑ j : Fin (n+1), revWeight q n (n-j.val) * v j * w j := by
  simp only [revPair, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, smul_eq_mul, mul_assoc]

theorem revPair_cT (hq : 1 < q) (v w : CVec n) :
    revPair q n (cT q n v) w = revPair q n v (cT q n w) := by
  rw [revPair_apply, revPair_apply, cT_balance hq]

theorem revPair_walkPoly (hq : 1 < q) (k : ℕ) (v w : CVec n) :
    revPair q n (walkPoly q n k v) w = revPair q n v (walkPoly q n k w) := by
  induction k using Nat.strong_induction_on generalizing v w with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [walkPoly_succ]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_smul, map_sub]
      rw [ih k (by omega), ih (k-1) (by omega), revPair_cT hq,
        ← mul_apply_eq_comp (cT q n) (walkPoly q n k), (walkPoly_commute q n k).eq,
        mul_apply_eq_comp]

theorem revPair_walk (hq : 1 < q) (r : CRow n) (v w : CVec n) :
    revPair q n (walk q n r v) w = revPair q n v (walk q n r w) := by
  rw [walk_expansion hq]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, revPair_walkPoly hq]

theorem walk_balance (hq : 1 < q) (r : CRow n) (i j : Fin (n+1)) :
    revWeight q n (n-i.val) * walk q n r (Pi.single j 1) i =
      revWeight q n (n-j.val) * walk q n r (Pi.single i 1) j := by
  have h := revPair_walk hq r (Pi.single j 1) (Pi.single i 1)
  rw [revPair_apply, revPair_apply] at h
  simpa [Pi.single_apply, ite_mul, mul_ite] using h

theorem fullBlock_balance (hq : 1 < q) (u : ℂ) (n : ℕ)
    (hc : Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n) (i j : Fin (n+1)) :
    revWeight q n (n-i.val) * fullBlock q u n i j =
      revWeight q n (n-j.val) * fullBlock q u n j i := by
  have h := walk_balance hq ((LinearMap.proj 0 : CRow n) ∘ₗ (fullBlock q u n).mulVecLin) i j
  rw [← fullBlock_eq_walk hq u n hc, mulVecLin_apply, mulVecLin_apply,
    mulVec_single_one, mulVec_single_one] at h
  exact h

end RamifiedSiegelSeries

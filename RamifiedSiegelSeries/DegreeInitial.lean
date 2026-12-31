module

public import RamifiedSiegelSeries.RankPolynomial

/-! # Endpoint nonvanishing for the sharp degree argument -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion Polynomial
open scoped Classical

variable {m n h : ℕ} {p : Params}

theorem unitRankPoly_zero (p : Params) (u : Fin n → ℂ) :
    (unitRankPoly p u).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,unitRankPoly_eval]
  simp [unitProduct]

theorem rankPoly_zero (p : Params) (fuel : ℕ) (A : Fin n → ℕ) (u : Fin n → ℂ) :
    (rankPoly p fuel A u).coeff 0 = 1 := by
  induction fuel generalizing n with
  | zero => rw [rankPoly,unitRankPoly_zero]
  | succ fuel ih =>
    cases n with
    | zero => rw [rankPoly,unitRankPoly_zero]
    | succ n =>
      rw [rankPoly]
      dsimp only
      split
      · rw [unitRankPoly_zero]
      rw [coeff_add,ih,coeff_zero_eq_eval_zero]; simp

theorem unitRankPoly_top (hz : p.z ≠ 0) (hg : p.g ≠ 0) (hT : p.pi*p.T ≠ 0)
    (u : Fin n → ℂ) (hu : ∀ i, u i^2 = 1) :
    (unitRankPoly p u).coeff n ≠ 0 := by
  induction n with
  | zero => rw [unitRankPoly_zero]; exact one_ne_zero
  | succ n ih =>
    let v := Fin.tail u
    have hv (i) : v i^2 = 1 := hu _
    have hu' (i) : u i ≠ 0 := fun e => by simpa [e] using hu i
    have hv' : (∏ i, v i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hu' _
    have hf : unitFactor p v (u 0) ≠ 0 := by
      rw [unitFactor_parity hz]
      split
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hz hg)) hv') hT)
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hz hg))
        (mul_ne_zero (hu' _) hv')) hT
    have he : unitRankPoly p u = (1 + C (unitFactor p v (u 0)) * X) * unitRankPoly p v := by
      apply Polynomial.funext
      intro y
      rw [unitRankPoly_eval,eval_mul,unitRankPoly_eval,eval_add,eval_one,
        eval_mul,eval_C,eval_X,← unitProduct_cons hz _ _ _ hv]
      rw [show Fin.cons (u 0) v = u from Fin.cons_self_tail u]
    have hb (k : ℕ) (w : Fin k → ℂ) (hw : ∀ i, w i^2 = 1) : (unitRankPoly p w).natDegree ≤ k := by
      induction k with
      | zero => simp [unitRankPoly]
      | succ k h =>
        have e : unitRankPoly p w =
            (1 + C (unitFactor p (Fin.tail w) (w 0)) * X) * unitRankPoly p (Fin.tail w) := by
          apply Polynomial.funext
          intro y
          rw [unitRankPoly_eval,eval_mul,unitRankPoly_eval,eval_add,eval_one,
            eval_mul,eval_C,eval_X,← unitProduct_cons hz (Fin.tail w) _ _ (fun i => hw i.succ),Fin.cons_self_tail]
        rw [e]
        conv_rhs => rw [add_comm]
        exact natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
          (h (Fin.tail w) (fun i => hw i.succ)))
    rw [he,add_mul,one_mul,coeff_add,coeff_eq_zero_of_natDegree_lt
      ((hb _ v hv).trans_lt (Nat.lt_succ_self n)),zero_add,mul_assoc,coeff_C_mul,coeff_X_mul]
    exact mul_ne_zero hf (ih v hv)

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)]

theorem periodSum_rank_coeff (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ ω (-1))
    (hpi : (ω (algebraMap O F π))⁻¹ = p.pi * p.T)
    (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h)
    (t : Fin (n+1)) :
    periodSum hψ (diagonal (diagonalData π A α)) (standardSection π ω t) (h+1) =
      (rankPolynomial p A (signs ω α)).coeff (n-t.val) := by
  have H : rankPolynomial p A (signs ω α) =
      ∑ j : Fin (n+1), C (periodSum hψ (diagonal (diagonalData π A α))
        (standardSection π ω j) (h+1)) * X^(n-j.val) := by
    apply Polynomial.funext
    intro Y
    rw [rankPolynomial,rankPoly_eval,← periodSum_recursion hp ht hψ hω hq hg hpi Y _ hα hm le_rfl]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,periodSum,
      weightedSum,sectionWeight,generator,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun S _ => ?_
    rw [mul_comm _ (Y ^ _),mul_assoc]
  rw [H,finsetSum_coeff,sum_eq_single_of_mem t (mem_univ t),coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ hj
  rw [coeff_C_mul_X_pow,ite_eq_right]
  omega

end RamifiedSiegelSeries.Local

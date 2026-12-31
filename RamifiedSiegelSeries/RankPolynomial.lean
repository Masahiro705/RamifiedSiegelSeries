module

public import RamifiedSiegelSeries.RankRecursion

/-! # Recover a single ramified Siegel series by coefficient extraction

The polynomial variable marks n−t, separately from T in the parameters.
No residue-ring enumeration is used to construct this polynomial.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion Polynomial MeasureTheory
open scoped Classical

variable {m n : ℕ}

def unitRankPoly (p : Params) (u : Fin m → ℂ) : ℂ[X] :=
  (∏ j ∈ range (m/2), (1 - (C ((p.z*p.g)^(2*j+1)) * (C (p.pi*p.T)*X))^2)) *
    if m%2 = 1 then 1 + C ((p.z*p.g)^m * ∏ i, u i) * (C (p.pi*p.T)*X) else 1

theorem unitRankPoly_eval (p : Params) (u : Fin m → ℂ) (Y : ℂ) :
    (unitRankPoly p u).eval Y = unitProduct p u Y := by
  unfold unitRankPoly unitProduct
  split <;> simp only [eval_mul,eval_prod,eval_sub,eval_C,eval_X,eval_one,eval_add,eval_pow]

noncomputable def rankPoly (p : Params) : ℕ → {n : ℕ} → (Fin n → ℕ) → (Fin n → ℂ) → ℂ[X]
  | 0, _, _, u => unitRankPoly p u
  | _+1, 0, _, u => unitRankPoly p u
  | fuel+1, _+1, A, u =>
    let i := largest A
    if A i = 0 then unitRankPoly p u else
    let B := omitAt i A
    let v := omitAt i u
    let d := A i - 1
    rankPoly p fuel (Fin.cons d B) (Fin.cons (u i) v) +
      C (oneStepCoeff p B v (u i) d) * X * rankPoly p fuel B v

theorem rankPoly_eval (p : Params) (Y : ℂ) (fuel : ℕ) (A : Fin n → ℕ) (u : Fin n → ℂ) :
    (rankPoly p fuel A u).eval Y = evaluateRanks p Y fuel A u := by
  induction fuel generalizing n with
  | zero => rw [rankPoly,evaluateRanks,unitRankPoly_eval]
  | succ fuel ih =>
    cases n with
    | zero => rw [rankPoly,evaluateRanks,unitRankPoly_eval]
    | succ n =>
      rw [rankPoly,evaluateRanks]
      dsimp only
      split
      · rw [unitRankPoly_eval]
      rw [eval_add,eval_mul,eval_mul,eval_X,eval_C,ih,ih]

/-- The valuation sum bounds the depth of each branch. -/
def rankPolynomial (p : Params) (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ[X] :=
  rankPoly p (∑ i, A i) A u

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] {z : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))

include hl hv hp ht hω hz hα

theorem siegel_rank_polynomial (σ : ℂ) :
    rankPolynomial (seriesParams hψ ω z σ) A (signs ω α) =
      ∑ t : Fin (n+1),
        C (uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t) * X^(n-t.val) := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let χ := centered π ω n (center n σ)
  let p := seriesParams hψ ω z σ
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) n (center n σ)
  have he (u : O) (hu : IsUnit u) : χ (algebraMap O F u) = ω (algebraMap O F u) :=
    inducing_unit (inverseNorm_spec F hp) _ _ hu
  have hg : p.z * p.g = rankOneGauss hψ χ (-1) := by
    rw [rankOneGauss_eq (χ := ω) hp hψ he]
    change z * (rankOneGauss hψ ω (-1) / z) = _
    exact mul_div_cancel₀ _ hz0
  have hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T := by
    dsimp only [χ]
    rw [centered_shift _ _ _ hψ.map_ne,(inverseNorm_spec F hp).2.2,Complex.ofReal_natCast,mul_inv]
    simp [p,seriesParams,Complex.cpow_neg]
  have hu : signs χ α = signs ω α := funext fun i => he _ (hα i).neg
  have hm (i : Fin n) : A i ≤ ∑ j, A j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hb : PolarBound π (∑ j, A j) (diagonal (diagonalData π A α)) :=
    PolarBound.diag_of_dvd ht (fun i =>
      (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hm i)) _))
  apply Polynomial.funext
  intro Y
  rw [rankPolynomial,rankPoly_eval, ← hu,
    ← periodSum_recursion hp ht hψ (χ := χ) hc (p := p) hz hg hpi Y _ hα hm le_rfl]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,uncenteredSeries,
    siegelSeries_eq_periodSum hl hv hp ht hω hψ hb,periodSum,
    weightedSum,sectionWeight,generator,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun S _ => ?_
  rw [mul_comm _ (Y ^ _),mul_assoc]
  rfl

/-- Arbitrary degree, arbitrary order, with no separation condition on
the elementary divisors. All dependence on the units is through their signs. -/
theorem siegel_recursive (σ : ℂ) (t : Fin (n+1)) :
    uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
      (rankPolynomial (seriesParams hψ ω z σ) A (signs ω α)).coeff (n-t.val) := by
  rw [siegel_rank_polynomial hl hv hp ht hψ hω hz A α hα,finsetSum_coeff,
    sum_eq_single_of_mem t (mem_univ t),coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ hj
  rw [coeff_C_mul_X_pow,ite_eq_right]
  omega

end RamifiedSiegelSeries.Local

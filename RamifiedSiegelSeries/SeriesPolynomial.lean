module

public import RamifiedSiegelSeries.SeriesPolynomialOrder
public import RamifiedSiegelSeries.StableEquation
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial dependence on the unramified parameter

The terms on the cell indexed by t have exponents from n−t to r(n−t)
at level r. Their coefficients use only the restriction of the parameter
to integral units. The same polynomial at the stabilization level
evaluates the stable series for every twist with this restriction.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial MeasureTheory

variable {n h e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem periodSum_polynomial (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (T : Matrix (Fin n) (Fin n) O)
    (r : ℕ) [Fintype (Level π r)] [DecidableEq (Level π r)]
    (t : Fin (n+1)) (ω : O → ℂ) :
    ∃ P : ℂ[X], P.natDegree ≤ r * (n-t.val) ∧ X^(n-t.val) ∣ P ∧
      ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
        (∀ a : O, IsUnit a → χ (algebraMap O F a) = ω a) →
        StandardSection π χ t f →
        periodSum hψ T f r = P.eval (χ (algebraMap O F π))⁻¹ := by
  have term (S : Sym n (Level π r)) :
      ∃ p : ℂ[X], p.natDegree ≤ r*(n-t.val) ∧ X^(n-t.val) ∣ p ∧
        ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
          (∀ a : O, IsUnit a → χ (algebraMap O F a) = ω a) →
          StandardSection π χ t f →
          sectionWeight π f r S * hψ.level r (-pair (reduceMatrix π r T) S.val) =
            p.eval (χ (algebraMap O F π))⁻¹ := by
    obtain ⟨j,k,u,hlo,hhi,hv⟩ := openCell_denominator (F := F) hp ht r (symRep π r S)
    by_cases hj : j=t
    · subst j
      refine ⟨C (ω (u:O) * hψ.level r (-pair (reduceMatrix π r T) S.val)) * X^k, ?_, ?_, ?_⟩
      · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hhi)
      · exact dvd_mul_of_dvd_right (pow_dvd_pow X hlo) _
      · intro χ f hχ hw hf
        rw [sectionWeight, hv χ f hχ hf.1, weylValue, hf.2.1, mul_one, hw _ u.isUnit,
          eval_mul, eval_C, eval_pow, eval_X, mul_right_comm]
    · refine ⟨0, by simp, dvd_zero _, ?_⟩
      intro χ f hχ hw hf
      rw [sectionWeight, hv χ f hχ hf.1, weylValue, hf.weyl_apply hp j, ite_eq_right hj,
        mul_zero, zero_mul, eval_zero]
  choose p hd hdiv hv using term
  refine ⟨∑ S, p S, natDegree_sum_le_of_forall_le _ _ (fun S _ => hd S),
    Finset.dvd_sum (fun S _ => hdiv S), ?_⟩
  intro χ f hχ hw hf
  rw [periodSum, weightedSum, eval_finsetSum]
  exact Finset.sum_congr rfl (fun S _ => hv S χ f hχ hw hf)

variable [Finite (Level π 1)] [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}
    [μ.IsAddLeftInvariant] {T : Matrix (Fin n) (Fin n) O}

/-- The bound applies even if the series vanishes identically. -/
theorem stableSeries_polynomial [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h T) (he : (2:O) ∣ π^e ∨ h ≤ e) (t : Fin (n+1)) (ω : O → ℂ) :
    ∃ P : ℂ[X], P.natDegree ≤ cutoff h 1 e * (n-t.val) ∧ X^(n-t.val) ∣ P ∧
      ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
        (∀ a : O, IsUnit a → χ (algebraMap O F a) = ω a) →
        StandardSection π χ t f →
        stableSeries π μ ψ T f = P.eval (χ (algebraMap O F π))⁻¹ := by
  classical
  let d := cutoff h 1 e
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero d)
  obtain ⟨P,hd,hdiv,H⟩ := periodSum_polynomial hp ht hψ T d t ω
  refine ⟨P,hd,hdiv,fun χ f hχ hw hf => ?_⟩
  rw [← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1)
      hf.1.toSiegel.cellLaws hb he d le_rfl]
  exact (truncatedSeries_eq hl hv hψ T hf.1.toSiegel.mul_unipotent).trans (H χ f hχ hw hf)

end RamifiedSiegelSeries.Local

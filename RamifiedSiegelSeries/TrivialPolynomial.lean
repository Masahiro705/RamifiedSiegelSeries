module

public import RamifiedSiegelSeries.TrivialRational

/-!
# Polynomiality and the last coordinate

At level r the coefficients are monomials supported in the interval
from n−t to r(n−t). At r = h+1 this gives the stabilized vector.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Polynomial MeasureTheory Filter

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {n h : ℕ} {ψ : AddChar F ℂ}

theorem periodSum_polynomial (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (T : Matrix (Fin n) (Fin n) O)
    (r : ℕ) [∀ k, Fintype (Level π k)] [DecidableEq (Level π r)]
    (t : Fin (n+1)) :
    ∃ P : ℂ[X], P.natDegree ≤ r * (n-t.val) ∧ X^(n-t.val) ∣ P ∧
      ∀ s : ℂ, periodSum hψ T (sectionAt π 1 s t) r =
        P.eval (centered π (1 : F → ℂ) n s (algebraMap O F π))⁻¹ := by
  have term (S : Sym n (Level π r)) :
      ∃ p : ℂ[X], p.natDegree ≤ r*(n-t.val) ∧ X^(n-t.val) ∣ p ∧
        ∀ s : ℂ, sectionWeight π (sectionAt π (1 : F → ℂ) s t) r S *
          hψ.level r (-pair (reduceMatrix π r T) S.val) =
            p.eval (centered π (1 : F → ℂ) n s (algebraMap O F π))⁻¹ := by
    obtain ⟨j,k,hlo,hhi,_,hw⟩ := section_monomial F hp ht S
    by_cases hj : j = t
    · subst j
      refine ⟨C (hψ.level r (-pair (reduceMatrix π r T) S.val)) * X^k,
        (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hhi),
        dvd_mul_of_dvd_right (pow_dvd_pow X hlo) _, fun s => ?_⟩
      rw [hw,ite_eq_left rfl, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    exact ⟨0, by simp, dvd_zero _, fun s => by rw [hw,ite_eq_right hj,zero_mul,eval_zero]⟩
  choose p hd hdiv hv using term
  refine ⟨∑ S, p S, natDegree_sum_le_of_forall_le _ _ (fun S _ => hd S),
    Finset.dvd_sum (fun S _ => hdiv S), fun s => ?_⟩
  rw [periodSum, weightedSum, eval_finsetSum]
  exact Finset.sum_congr rfl (fun S _ => hv S s)

variable [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}
    {T : Matrix (Fin n) (Fin n) O}

theorem siegelSeries_polynomial [μ.IsAddLeftInvariant] [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h T) (t : Fin (n+1)) :
    ∃ P : ℂ[X], P.natDegree ≤ (h+1) * (n-t.val) ∧ X^(n-t.val) ∣ P ∧
      ∀ s : ℂ, siegelSeries π μ ψ T 1 s t = P.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) := by
  classical
  let _ : ∀ r, Fintype (Level π r) := fun r => @Fintype.ofFinite _ (level_finite hp.ne_zero r)
  obtain ⟨P,hd,hdiv,H⟩ := periodSum_polynomial hp ht hψ T (h+1) t
  let a := (centered π (1 : F → ℂ) n 0 (algebraMap O F π))⁻¹
  refine ⟨P.comp (C a * X), ?_, ?_, fun s => ?_⟩
  · rw [natDegree_comp]
    have ha := (natDegree_C_mul_le a X).trans natDegree_X_le
    exact (Nat.mul_le_mul_left _ ha).trans (by simpa using hd)
  · obtain ⟨Q,hQ⟩ := hdiv
    rw [hQ, mul_comp, pow_comp, X_comp, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
    have hf := standard F hp s t
    rw [siegelSeries,← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1)
      hf.1.toSiegel.cellLaws hb he (h+1) (by simp [cutoff]),
      truncatedSeries_eq hl hv hψ T hf.1.toSiegel.mul_unipotent,H,
      centered,inducing_uniformizer_inv hp (inverseNorm_spec F hp),eval_comp,
      eval_mul,eval_C,eval_X]
    rfl

theorem sectionAt_last (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (n : ℕ) (s : ℂ) :
    sectionAt π (1 : F → ℂ) s (Fin.last n) = longSection O (centered π 1 n s) :=
  (standard F hp s (Fin.last n)).unique
    (longSection_standard n hp.not_isUnit (unitParameter F hp n s)
      (tame F hp n s) (fun a ha => by rw [unit hp n s ha,one_pow]))

theorem siegelSeries_last (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (T : Matrix (Fin n) (Fin n) O) (s : ℂ) :
    siegelSeries π μ ψ T 1 s (Fin.last n) = 1 := by
  simp only [siegelSeries,sectionAt_last F hp,stableSeries,
    longSection_truncatedSeries hl hv (one F hp n s) hψ T]
  exact tendsto_const_nhds.limUnder_eq

end RamifiedSiegelSeries.Local.Trivial

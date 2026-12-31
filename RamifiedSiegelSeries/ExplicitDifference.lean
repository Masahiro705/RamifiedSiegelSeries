module

public import RamifiedSiegelSeries.DifferenceStep

/-! # One- and two-step difference formulae with explicit coefficients

The same finite product used by the insertion proof is obtained here
from the stabilized Jacquet integral, with no partition identity as input.
The distinguished entry is placed first, the others may be unsorted.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [Finite (Level π 1)] {m e : ℕ} {z : ℂ}
    {A : Fin m → ℕ} {α : Fin m → O} {a : O}

def seriesParams (hψ : ConductorZero π ψ) (ω : F → ℂ) (z σ : ℂ) : Params :=
  let _ := Fintype.ofFinite (Level π 1)
  ⟨z,(ω (algebraMap O F π))⁻¹, (Nat.card (Level π 1) : ℂ)^(-σ),
    rankOneGauss hψ ω (-1) / z⟩

def raiseForm (π : O) (A : Fin m → ℕ) (α : Fin m → O) (a : O) (e : ℕ) :=
  diagonal (Fin.cons (π^e*a) (diagonalData π A α))

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] [Finite (Level π 1)] in
theorem step_pair (p : Params) (hz : p.z ≠ 0) (hpi : p.pi ^ 2 = 1) (hA : ∀ i, A i ≤ e)
    (u : Fin m → ℂ) (v : ℂ) :
    oneStepCoeff p A u v (e+1) + oneStepCoeff p A u v e =
      Insertion.coefficient p u v A e := by
  have h1 (i : Fin m) := (hA i).trans (Nat.le_succ e)
  have hr : r A (e+1+2) = r A (e+1) := by
    have hpar (i : Fin m) : (e+1+2 - A i) % 2 = (e+1 - A i) % 2 := by
      have := hA i
      omega
    simp only [r,hpar]
  unfold oneStepCoeff
  rw [P_add_two p u hpi h1, hr, Insertion.coefficient]
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  by_cases ho : r A (e+1) % 2 = 1
  · simp only [U, V, ho, ite_true, pow_succ p.q (m+1)]
    field_simp
    ring
  · simp only [U, V, ho, ite_false]
    ring

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)

include hp ht hω hz hα ha

theorem differenceCoeff_one_step (hA : ∀ i, A i ≤ e+1) (σ : ℂ) :
    differenceCoeff hp hψ ω σ (diagonalData π A α) (π^e*a) (π^(e+1)*a) (e+1) =
      oneStepCoeff (seriesParams hψ ω z σ) A (signs ω α) (ω (algebraMap O F (-a))) e := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let χ := centered π ω m (center m σ)
  let p := seriesParams hψ ω z σ
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) m (center m σ)
  have he (u : O) (hu : IsUnit u) : χ (algebraMap O F u) = ω (algebraMap O F u) :=
    inducing_unit (inverseNorm_spec F hp) _ _ hu
  have hg : p.z * p.g = rankOneGauss hψ χ (-1) := by
    rw [rankOneGauss_eq (χ := ω) hp hψ he]
    change z * (rankOneGauss hψ ω (-1) / z) = _
    exact mul_div_cancel₀ _ hz0
  have hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T := by
    dsimp only [χ]
    rw [centered_shift _ _ _ hψ.map_ne, (inverseNorm_spec F hp).2.2,
      Complex.ofReal_natCast,mul_inv]
    simp [p,seriesParams,Complex.cpow_neg]
  have hu : signs χ α = signs ω α := funext fun i => he _ (hα i).neg
  have H := levelDifference_one_step hp ht hψ (χ := χ) hc (p := p) hz hg hpi hα ha hA
  rw [hu,he _ ha.neg] at H
  exact H

variable [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} {ν : Measure (Sym2 (Fin m) → F)}
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
include hl hv hl' hv'

/-- The one-step formula even if the increased exponent ties the maximum. -/
theorem siegel_one_step (hA : ∀ i, A i ≤ e+1) (σ : ℂ) (t : Fin (m+1)) :
    uncenteredSeries π μ ψ (raiseForm π A α a (e+1)) ω σ t.castSucc -
      uncenteredSeries π μ ψ (raiseForm π A α a e) ω σ t.castSucc =
    oneStepCoeff (seriesParams hψ ω z σ) A (signs ω α) (ω (algebraMap O F (-a))) e *
      uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) ω σ t := by
  have hb (i : Fin m) : diagonalData π A α i ∣ π^(e+1) :=
    (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hA i)) _)
  have hd : π^e ∣ π^(e+1)*a - π^e*a :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _) (dvd_mul_right _ _)
  rw [← differenceCoeff_one_step hp ht hψ hω hz hα ha hA]
  exact siegel_difference hl hv hl' hv' hp ht hψ hω hd hb hb
    (ha.dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow _ (Nat.le_succ _)) _))
    (ha.dvd_mul_right.mp dvd_rfl) σ t

/-- The three-layer coefficient, common to all sections, for arbitrary
rank and arbitrary multiplicity of the largest elementary divisor. -/
theorem siegel_two_step (hπ : ω (algebraMap O F π)^2 = 1)
    (hA : ∀ i, A i ≤ e) (σ : ℂ) (t : Fin (m+1)) :
    uncenteredSeries π μ ψ (raiseForm π A α a (e+2)) ω σ t.castSucc -
      uncenteredSeries π μ ψ (raiseForm π A α a e) ω σ t.castSucc =
    Insertion.coefficient (seriesParams hψ ω z σ) (signs ω α) (ω (algebraMap O F (-a))) A e *
      uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) ω σ t := by
  have hs {d : ℕ} (h : ∀ i, A i ≤ d+1) := siegel_one_step hp ht hψ hω hz hα ha hl hv hl' hv' h
  have h1 (i : Fin m) := (hA i).trans (Nat.le_succ e)
  have h2 (i : Fin m) := (h1 i).trans (Nat.le_succ (e+1))
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hsq : (seriesParams hψ ω z σ).pi^2 = 1 := by simp [seriesParams,inv_pow,hπ]
  rw [← sub_add_sub_cancel _ (uncenteredSeries π μ ψ (raiseForm π A α a (e+1)) ω σ t.castSucc),
    hs h2,hs h1,← add_mul,step_pair _ hz0 hsq hA]

end RamifiedSiegelSeries.Local

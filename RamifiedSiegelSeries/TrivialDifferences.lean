module

public import RamifiedSiegelSeries.TrivialStep
public import RamifiedSiegelSeries.TrivialProducts

/-!
# Gunji's trivial-character Fourier difference in the characteristic basis

We prove the two-step identity of Theorem 4.1 via two one-step differences.
The quadratic character here only evaluates scalar Gaussian sums.
Every Siegel series in these statements is untwisted.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix MeasureTheory Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [Finite (Level π 1)] {m e : ℕ} {z : ℂ}
    {A : Fin m → ℕ} {α : Fin m → O} {a : O}

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)

variable (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (hπ : ω (algebraMap O F π) = 1)
include hp ht hω hz hα ha hsq hπ

theorem differenceCoeff_one_step (hA : ∀ i, A i ≤ e+1) (σ : ℂ) :
    differenceCoeff hp hψ 1 σ (diagonalData π A α) (π^e*a) (π^(e+1)*a) (e+1) =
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
  have H := levelDifference_one_step hp ht hψ (χ := χ) hc hω hπ (σ := σ) (pivot_factor hsq _ _) (fun a ha => (he a ha).symm) (p := p) hz hg hpi hα ha hA
  rw [hu,he _ ha.neg] at H
  exact H

variable [MeasurableSpace F] [MeasurableAdd F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} {ν : Measure (Sym2 (Fin m) → F)}
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
include hl hv hl' hv'

/-- The one-step formula even if the increased exponent ties the maximum. -/
theorem siegel_one_step (hA : ∀ i, A i ≤ e+1) (σ : ℂ) (t : Fin (m+1)) :
    uncenteredSeries π μ ψ (raiseForm π A α a (e+1)) 1 σ t.castSucc -
      uncenteredSeries π μ ψ (raiseForm π A α a e) 1 σ t.castSucc =
    oneStepCoeff (seriesParams hψ ω z σ) A (signs ω α) (ω (algebraMap O F (-a))) e *
      uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) 1 σ t := by
  have hb (i : Fin m) : diagonalData π A α i ∣ π^(e+1) :=
    (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hA i)) _)
  have hd : π^e ∣ π^(e+1)*a - π^e*a :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _) (dvd_mul_right _ _)
  rw [← differenceCoeff_one_step hp ht hψ hω hz hα ha hsq hπ hA]
  exact siegel_difference hl hv hl' hv' hp ht hψ hd hb hb
    (ha.dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow _ (Nat.le_succ _)) _))
    (ha.dvd_mul_right.mp dvd_rfl) σ t

/-- The three-layer coefficient, common to all sections, for arbitrary
rank and arbitrary multiplicity of the largest elementary divisor. -/
theorem siegel_two_step
    (hA : ∀ i, A i ≤ e) (σ : ℂ) (t : Fin (m+1)) :
    uncenteredSeries π μ ψ (raiseForm π A α a (e+2)) 1 σ t.castSucc -
      uncenteredSeries π μ ψ (raiseForm π A α a e) 1 σ t.castSucc =
    gunjiStep hψ ω z A α a e σ *
      uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) 1 σ t := by
  have hs {d : ℕ} (h : ∀ i, A i ≤ d+1) := siegel_one_step hp ht hψ hω hz hα ha hsq hπ hl hv hl' hv' h
  have h1 (i : Fin m) := (hA i).trans (Nat.le_succ e)
  have h2 (i : Fin m) := (h1 i).trans (Nat.le_succ (e+1))
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hsqp : (seriesParams hψ ω z σ).pi^2 = 1 := by simp [seriesParams,hπ]
  rw [← sub_add_sub_cancel _ (uncenteredSeries π μ ψ (raiseForm π A α a (e+1)) 1 σ t.castSucc),
    hs h2,hs h1,← add_mul,step_pair _ hz0 hsqp hA,gunjiStep]

/-- Gunji's trivial-character characteristic sections (mixed parity). -/
def characteristicSeries {n : ℕ} (π : O) [Finite (Level π 1)]
    (μ : Measure (Sym2 (Fin n) → F)) (ψ : AddChar F ℂ)
    (T : Matrix (Fin n) (Fin n) O) (σ : ℂ) : CVec n :=
  Gunji.Trivial.B (Nat.card (Level π 1)) (gunjiX π σ) n *ᵥ uncenteredSeries π μ ψ T 1 σ

/-- The same scalar works in every characteristic coordinate. -/
theorem characteristic_two_step (hA : ∀ i, A i ≤ e) (σ : ℂ) (t : Fin (m+1)) :
    characteristicSeries π μ ψ (raiseForm π A α a (e+2)) σ t.castSucc -
      characteristicSeries π μ ψ (raiseForm π A α a e) σ t.castSucc =
    gunjiStep hψ ω z A α a e σ *
      characteristicSeries π ν ψ (diagonal (diagonalData π A α)) σ t := by
  simp only [characteristicSeries,mulVec,dotProduct,← Finset.sum_sub_distrib,← mul_sub]
  rw [Fin.sum_univ_castSucc]
  have he (d : ℕ) : uncenteredSeries π μ ψ (raiseForm π A α a d) 1 σ (Fin.last (m+1)) = 1 :=
    siegelSeries_last hl hv hp hψ _ _
  rw [he,he,sub_self,mul_zero,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [siegel_two_step hp ht hψ hω hz hα ha hsq hπ hl hv hl' hv' hA,mul_left_comm,
      Gunji.Trivial.B_apply,Gunji.Trivial.B_apply]
    rfl

end RamifiedSiegelSeries.Local.Trivial

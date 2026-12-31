module

public import RamifiedSiegelSeries.WeylIntegral
public import RamifiedSiegelSeries.WeylSection
public import RamifiedSiegelSeries.InverseNorm
public import RamifiedSiegelSeries.SeriesPolynomialTwist

/-!
# Ramified Siegel series and the centered functional equation

The standard sections and the inverse norm are constructed from the local
data. The matrix entries and the local coefficient are independent Haar
integrals. No eigenvector, polynomiality, or functional equation hypothesis
is imposed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] {n h : ℕ}

def centered (π : O) [Finite (Level π 1)] (ω : F → ℂ) (n : ℕ) (s : ℂ) :=
  inducing ω (inverseNorm π F) n s

def sectionAt (π : O) [Finite (Level π 1)] (ω : F → ℂ) (s : ℂ) (t : Fin (n+1)) :=
  standardSection π (centered π ω n s) t

variable {π : O} [Finite (Level π 1)] {ω : F → ℂ} {s : ℂ}

theorem sectionAt_standard (hp : Irreducible π) (hω : TameQuadratic π ω)
    (s : ℂ) (t : Fin (n+1)) : StandardSection π (centered π ω n s) t (sectionAt π ω s t) := by
  have H := hω.inducing_tame hp (inverseNorm_spec F hp) n s
  exact standardSection_standard hp.not_isUnit H.unitParameter H.2.1 H.2.2.1 t

omit [IsFractionRing O F] [Finite (Level π 1)] in
theorem exists_polarBound {C : Matrix (Fin n) (Fin n) O} (hp : Irreducible π)
    (hn : (C+Cᵀ).det ≠ 0) : ∃ h, PolarBound π h C := by
  obtain ⟨h,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn hp
  exact ⟨h, PolarBound.of_det_dvd ⟨↑u,hu.symm⟩⟩

variable [MeasurableSpace F]

/-- The stabilized Fourier integral in the standard Weyl basis. -/
def siegelSeries (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (s : ℂ) : CVec n :=
  fun t => stableSeries π μ ψ C (sectionAt π ω s t)

/-- Entries are the unnormalized intertwining integrals evaluated at Weyl elements. -/
def intertwiningMatrix (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ω : F → ℂ) (s : ℂ) : Square n :=
  integralMatrix O μ (sectionAt π ω s)

/-- A cutoff-independent local coefficient, evaluated on the long Weyl section. -/
def localCoefficient (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (s : ℂ) : ℂ :=
  stableSeries π μ ψ C (intertwiner μ (longSection O (centered π ω n s)))

variable {ψ : AddChar F ℂ} {C : Matrix (Fin n) (Fin n) O}
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem siegelSeries_polynomial [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h C) (hω : TameQuadratic π ω) (t : Fin (n+1)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ (h+1) * (n-t.val) ∧ Polynomial.X^(n-t.val) ∣ P ∧
      ∀ s : ℂ, siegelSeries π μ ψ C ω s t = P.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) := by
  obtain ⟨P,hd,ho,he⟩ := stableSeries_inducing_polynomial hl hv hp ht hψ hb
    (inverseNorm_spec F hp) hω t
  exact ⟨P,hd,ho,fun s => he s _ (sectionAt_standard hp hω s t)⟩

variable [MeasurableAdd₂ F] [MeasurableMul₂ F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2)

include hl hv hp hω hsq hr

theorem intertwiningMatrix_integrable (i j : Fin (n+1)) :
    Integrable (intertwiningKernel (sectionAt π ω s j) ((weyl O i).map (algebraMap O F))) μ :=
  (sectionAt_standard hp hω s j).integrable_weyl hl hv hp
    (hω.inducing_tame hp (inverseNorm_spec F hp) n s).unitParameter
    (hω.inducing_absolute hp (inverseNorm_spec F hp) hsq hr) i

include hψ

theorem siegelSeries_integral (C : Matrix (Fin n) (Fin n) O) (j : Fin (n+1)) :
    Integrable (siegelIntegrand ψ C (fun X => sectionAt π ω s j (bigCell X))) μ ∧
    siegelSeries π μ ψ C ω s j = ramifiedSeries μ ψ C (sectionAt π ω s j) := by
  have hi := (sectionAt_standard hp hω s j).integrable hl hv hp
    (hω.inducing_tame hp (inverseNorm_spec F hp) n s).unitParameter
    (hω.inducing_absolute hp (inverseNorm_spec F hp) hsq hr) hψ C
  exact ⟨hi, stableSeries_eq_integral hl hp hi⟩

variable [MeasurableNeg F] [MeasurableSingletonClass F]
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
include ht ν

theorem localCoefficient_integral (hb : PolarBound π h C) :
    Integrable (fun y => gammaKernel π (h+1) ψ C (centered π ω n s)
      ((symEntryEquiv n F).symm y)) μ ∧
    localCoefficient π μ ψ C ω s = gammaIntegral π (h+1) μ ψ C (centered π ω n s) := by
  have H := hω.inducing_tame hp (inverseNorm_spec F hp) n s
  have R := hω.inducing_absolute hp (inverseNorm_spec F hp) hsq hr
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
  have hd : cutoff h 1 0 ≤ h+1 := by simp [cutoff]
  exact ⟨gammaKernel_integrable ν hl hv hp H.unitParameter R H.2.1 H.2.2.1 hψ hb he hd,
    (gammaIntegral_eq_longSection ν hl hv hp H.unitParameter R H.2.1 H.2.2.1 hψ hb he hd).symm⟩

/-- The ramified Siegel series functional equation, in every degree.
Matrices act on columns of section coefficients, so the Fourier vector is a row. -/
theorem functional_equation (hn : (C+Cᵀ).det ≠ 0) (j : Fin (n+1)) :
    ∑ i, intertwiningMatrix π μ ω s i j * siegelSeries π μ ψ C ω (-s) i =
      localCoefficient π μ ψ C ω s * siegelSeries π μ ψ C ω s j := by
  obtain ⟨k,hb⟩ := exists_polarBound hp hn
  have hm := inverseNorm_spec F hp
  have H := hω.inducing_tame hp hm n s
  have R := hω.inducing_absolute hp hm hsq hr
  have he : (2:O) ∣ π^0 ∨ k ≤ 0 := Or.inl ht.dvd
  have hd : cutoff k 1 0 ≤ k+1 := by simp [cutoff]
  have hg := gammaIntegral_eq_longSection ν hl hv hp H.unitParameter R H.2.1 H.2.2.1 hψ hb he hd
  exact (matrix_functional_equation ν hl hv hp ht hψ hb hm H
    (hω.inducing_tame hp hm n (-s)) (hω.inducing_dual hp hm hsq n s)
    (fun a ha => by rw [inducing_unit hm n (-s) ha, inducing_unit hm n s ha]) R
    (sectionAt_standard hp hω s) (sectionAt_standard hp hω (-s)) j).trans
      (congrArg (· * siegelSeries π μ ψ C ω s j) hg)

end RamifiedSiegelSeries.Local

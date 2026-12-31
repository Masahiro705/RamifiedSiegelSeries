module

public import RamifiedSiegelSeries.LongSeries
public import RamifiedSiegelSeries.StandardConvergence

/-!
# The local coefficient from a single test section

Applying the functional equation to the long Weyl section, whose
Fourier coefficient is identically one, removes the dependence of the
determinant integral on any sufficiently large truncation parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {n d d' h e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {ψ : AddChar F ℂ} {C : Matrix (Fin n) (Fin n) O}
    [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] [Finite (Level π 1)]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F] [MeasurableNeg F]
    [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem gammaIntegral_eq_longSection
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (htr : ∀ a : O, π ∣ a-1 → χ (algebraMap O F a) = 1)
    (hq : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1)
    (hψ : ConductorZero π ψ) (hb : PolarBound π h C)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : cutoff h 1 e ≤ d) :
    gammaIntegral π d μ ψ C χ =
      stableSeries π μ ψ C (intertwiner μ (longSection O χ)) := by
  have hf := longSection_standard n hp.not_isUnit hm htr hq
  rw [hf.functional_equation ν hl hv hp hm hr hψ hb he hd,
    longSection_ramifiedSeries hl hv hf.1.char_one hψ, mul_one]

/-- Both bounds may be chosen independently. -/
theorem gammaIntegral_stable {h' e' : ℕ}
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (htr : ∀ a : O, π ∣ a-1 → χ (algebraMap O F a) = 1)
    (hq : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1)
    (hψ : ConductorZero π ψ) (hb : PolarBound π h C)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : cutoff h 1 e ≤ d)
    (hb' : PolarBound π h' C) (he' : (2:O) ∣ π^e' ∨ h' ≤ e') (hd' : cutoff h' 1 e' ≤ d') :
    gammaIntegral π d μ ψ C χ = gammaIntegral π d' μ ψ C χ :=
  (gammaIntegral_eq_longSection ν hl hv hp hm hr htr hq hψ hb he hd).trans
    (gammaIntegral_eq_longSection ν hl hv hp hm hr htr hq hψ hb' he' hd').symm

/-- The standard-section functional equation expressed without a choice
of a common cutoff or any comparison of two meromorphic quotients. -/
theorem StandardSection.functional_equation_long
    {t : Fin (n+1)} {f : Block n F → ℂ} (hf : StandardSection π χ t f)
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (htr : ∀ a : O, π ∣ a-1 → χ (algebraMap O F a) = 1)
    (hq : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1)
    (hψ : ConductorZero π ψ) (hb : PolarBound π h C) :
    stableSeries π μ ψ C (intertwiner μ f) =
      stableSeries π μ ψ C (intertwiner μ (longSection O χ)) * ramifiedSeries μ ψ C f := by
  have he : (2:O) ∣ π^h ∨ h ≤ h := Or.inr le_rfl
  rw [hf.functional_equation ν hl hv hp hm hr hψ hb he le_rfl,
    gammaIntegral_eq_longSection ν hl hv hp hm hr htr hq hψ hb he le_rfl]

omit [MeasurableNeg F] in
/-- The determinant integral really is absolutely convergent. This
rules out the default value of the integral of a non-integrable function. -/
theorem gammaKernel_integrable
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (htr : ∀ a : O, π ∣ a-1 → χ (algebraMap O F a) = 1)
    (hq : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1)
    (hψ : ConductorZero π ψ) (hb : PolarBound π h C)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : cutoff h 1 e ≤ d) :
    Integrable (fun y => gammaKernel π d ψ C χ ((symEntryEquiv n F).symm y)) μ := by
  classical
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ : ∀ k, DecidableEq (Level π k) := fun _ => Classical.typeDecidableEq _
  have := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  have hf := longSection_standard n hp.not_isUnit hm htr hq
  have hi := hf.converges hl hv hp hm hr d
  have hm' : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have hsum : Integrable (fun y => periodSum hψ C
      (fun g => longSection O χ (bigCell ((symEntryEquiv n F).symm y) * g)) d) μ :=
    integrable_finsetSum Finset.univ
      (f := fun X y => intertwiningKernel (longSection O χ)
        (bigCell (fractionSym F π d (symRep π d X))) y *
        hψ.level d (-pair (reduceMatrix π d C) X.val)) (fun i _ => (hi i).mul_const _)
  refine hsum.congr ?_
  filter_upwards [ae_isUnit_sym ν μ] with y hy
  have h := pointwise_equation (denominator_of_dvr F hp) hψ hm' hp.not_isUnit
    (by decide : 0 < 1) hf.1.toSiegel hb he hd _ hy
  rw [longSection_periodSum hl hv hψ hp.not_isUnit hm htr hq, mul_one] at h
  exact h

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.TranslatedPeriod
public import RamifiedSiegelSeries.SectionRamified
public import RamifiedSiegelSeries.Singular

/-!
# Functional equation for the standard intertwiner

Take the finite Fourier projector first, before integrating over Y.
The multiplier is a determinant integral independent of the section.
The equation needs no formula for the matrix of the operator.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory

variable {n d c h e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {ψ : AddChar F ℂ}
    {C : Matrix (Fin n) (Fin n) O}

open scoped Classical in
/-- The determinant kernel is cut off in the *inverse* variable.
No value assigned on the singular locus affects the integral. -/
def gammaKernel (π : O) (d : ℕ) (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O)
    (χ : F → ℂ) (Y : Sym n F) : ℂ :=
  if IsUnit Y.val then χ Y.val.det * ballPhase π d ψ C (symInv Y) else 0

def gammaIntegral [MeasurableSpace F] (π : O) (d : ℕ) (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (χ : F → ℂ) : ℂ :=
  ∫ y, gammaKernel π d ψ C χ ((symEntryEquiv n F).symm y) ∂μ

variable [IsDomain O] [IsFractionRing O F] [IsLocalRing O]
    [∀ k, Fintype (Level π k)] [∀ k, DecidableEq (Level π k)]

theorem pointwise_equation
    (hden : ∀ x : F, ∃ k : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ k * x)
    (hψ : ConductorZero π ψ) (hm : (Ideal.span {π}).IsMaximal)
    (hnu : ¬IsUnit π) (hc : 0 < c) (hf : IsSiegelSection π c χ f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) (Y : Sym n F) (hy : IsUnit Y.val) :
    periodSum hψ C (fun g => f (bigCell Y * g)) d =
      gammaKernel π d ψ C χ Y * periodSum hψ C f d := by
  rw [gammaKernel, ite_eq_left hy, mul_assoc, ← translatedPeriod_factor hden hψ hm hnu hc hf hb he hd]
  rw [translatedPeriod, Finset.mul_sum]
  unfold periodSum weightedSum sectionWeight
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [hf.bigCell_mul_bigCell _ _ hy, mul_assoc]

variable [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}

/-- Absolute convergence is only needed for finitely many values of
the standard intertwiner at each fixed truncation. -/
def ConvergesAt (π : O) (d : ℕ) (μ : Measure (Sym2 (Fin n) → F)) (f : Block n F → ℂ) :=
  ∀ X : Sym n (Level π d),
    Integrable (intertwiningKernel f (bigCell (fractionSym F π d (symRep π d X)))) μ

omit [IsDomain O] [IsFractionRing O F] [IsLocalRing O] in
theorem periodSum_intertwiner (hψ : ConductorZero π ψ)
    (C : Matrix (Fin n) (Fin n) O) (hi : ConvergesAt π d μ f) :
    periodSum hψ C (intertwiner μ f) d =
    ∫ y, periodSum hψ C (fun g => f (bigCell ((symEntryEquiv n F).symm y) * g)) d ∂μ := by
  unfold periodSum weightedSum sectionWeight intertwiner
  refine Eq.trans ?_ (integral_finsetSum (μ := μ) Finset.univ
    (f := fun X y => intertwiningKernel f (bigCell (fractionSym F π d (symRep π d X))) y *
      hψ.level d (-pair (reduceMatrix π d C) X.val))
    (fun i _ => (hi i).mul_const _)).symm
  refine Finset.sum_congr rfl fun X _ => ?_
  exact (integral_mul_const _ _).symm

variable [MeasurableAdd₂ F] [MeasurableMul₂ F] [MeasurableSingletonClass F]
    [SFinite μ] [μ.IsAddLeftInvariant]

theorem periodSum_equation (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hden : ∀ x : F, ∃ k : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ k * x)
    (hψ : ConductorZero π ψ) (hm : (Ideal.span {π}).IsMaximal)
    (hnu : ¬IsUnit π) (hc : 0 < c) (hf : IsSiegelSection π c χ f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) (hi : ConvergesAt π d μ f) :
    periodSum hψ C (intertwiner μ f) d =
      gammaIntegral π d μ ψ C χ * periodSum hψ C f d := by
  rw [periodSum_intertwiner hψ C hi, gammaIntegral, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_isUnit_sym ν μ] with y hy
  exact pointwise_equation hden hψ hm hnu hc hf hb he hd _ hy

/-- An identity of Haar integrals. The same determinant integral works for
all ramified sections at the chosen level. Only the inner intertwining
integral is over the full field. -/
theorem truncated_functional_equation (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hden : ∀ x : F, ∃ k : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ k * x)
    (hψ : ConductorZero π ψ) (hm : (Ideal.span {π}).IsMaximal)
    (hnu : ¬IsUnit π) (hc : 0 < c) (hf : RamifiedSection π c χ f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) (hi : ConvergesAt π d μ f) :
    truncatedSeries π d μ ψ C (intertwiner μ f) =
      gammaIntegral π d μ ψ C χ * truncatedSeries π d μ ψ C f := by
  rw [truncatedSeries_eq hl hv hψ C (intertwiner_periodic μ hf.toSiegel.mul_unipotent),
    truncatedSeries_eq hl hv hψ C hf.toSiegel.mul_unipotent]
  exact periodSum_equation ν hden hψ hm hnu hc hf.toSiegel hb he hd hi

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.HaarExhaustion
public import RamifiedSiegelSeries.SectionWeights
public import RamifiedSiegelSeries.Conductor
public import RamifiedSiegelSeries.ShiftFraction

/-! # The standard intertwining integral and the Jacquet integral

Use the lower diagonal block convention for the inducing character.
On the large cell the phase is ψ(−⟨C,X⟩). -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory

variable {n r d c h e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {ψ : AddChar F ℂ}
    {C : Matrix (Fin n) (Fin n) O}

def intertwiningKernel (f : Block n F → ℂ) (g : Block n F) (y : Sym2 (Fin n) → F) : ℂ :=
  f (bigCell ((symEntryEquiv n F).symm y) * g)

def intertwiner [MeasurableSpace F] (μ : Measure (Sym2 (Fin n) → F))
    (f : Block n F → ℂ) (g : Block n F) : ℂ :=
  ∫ y, intertwiningKernel f g y ∂μ

/-- The usual Haar integral when absolutely convergent. -/
def ramifiedSeries [MeasurableSpace F] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (f : Block n F → ℂ) : ℂ :=
  ∫ x, siegelIntegrand ψ C (fun X => f (bigCell X)) x ∂μ

def truncatedSeries [MeasurableSpace F] (π : O) (d : ℕ)
    (μ : Measure (Sym2 (Fin n) → F)) (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O)
    (f : Block n F → ℂ) : ℂ :=
  siegelIntegral π d μ ψ C (fun X => f (bigCell X))

variable [IsDomain O] [IsFractionRing O F]

/-- A finite presentation of the oscillatory integral, valid at every level. -/
def periodSum (hψ : ConductorZero π ψ) (C : Matrix (Fin n) (Fin n) O)
    (f : Block n F → ℂ) (r : ℕ) [Fintype (Level π r)] [DecidableEq (Level π r)] : ℂ :=
  weightedSum (hψ.level r) (reduceMatrix π r C) (sectionWeight π f r)

theorem reduce_periodic (hπ : π ≠ 0)
    (hf : ∀ x, ∀ A : Sym n O, f (x * unipotent (integralSym F A)) = f x)
    (A : Sym n O) : f (bigCell (fractionSym F π r A)) = sectionWeight π f r (reduceSym π r A) := by
  obtain ⟨D, hD⟩ := fractionSym_add_integral F hπ
    (show reduceSym π r A = reduceSym π r (symRep π r (reduceSym π r A)) by simp)
  rw [← bigCell_mul_unipotent _ _ _ hD, hf]
  rfl

omit [IsDomain O] [IsFractionRing O F] in
theorem intertwiner_periodic [MeasurableSpace F] (μ : Measure (Sym2 (Fin n) → F))
    (hf : ∀ x, ∀ A : Sym n O, f (x * unipotent (integralSym F A)) = f x)
    (x : Block n F) (A : Sym n O) :
    intertwiner μ f (x * unipotent (integralSym F A)) = intertwiner μ f x := by
  simp only [intertwiner, intertwiningKernel, ← Matrix.mul_assoc, hf]

theorem truncatedSeries_eq [MeasurableSpace F] [MeasurableAdd F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    [Fintype (Level π r)] [DecidableEq (Level π r)]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hψ : ConductorZero π ψ) (C : Matrix (Fin n) (Fin n) O)
    (hf : ∀ x, ∀ A : Sym n O, f (x * unipotent (integralSym F A)) = f x) :
    truncatedSeries π r μ ψ C f = periodSum hψ C f r :=
  siegelIntegral_eq_weightedSum (IsFractionRing.injective O F) hψ.ne hl hv C
    (fun a => (hψ.level_apply r a).symm) (reduce_periodic hψ.ne hf)

variable [IsLocalRing O] [∀ k, Fintype (Level π k)] [∀ k, DecidableEq (Level π k)]

theorem periodSum_stable (hψ : ConductorZero π ψ) (hm : (Ideal.span {π}).IsMaximal)
    (hnu : ¬IsUnit π) (hc : 0 < c) (hf : IsSiegelSection π c χ f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) :
    periodSum hψ C f d = periodSum hψ C f (cutoff h c e) :=
  weightedSum_stable hψ.ne hb he hψ.level (sectionWeight π f) (fun k _ => hψ.primitive hm k)
    (fun _ _ => hf.sectionWeight_invariant hψ.ne hnu hc _) hψ.compatible
    (hf.sectionWeight_lift hψ.ne) hd

theorem ramifiedSeries_eq [MeasurableSpace F] [MeasurableAdd F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hden : ∀ x : F, ∃ k : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ k * x)
    (hψ : ConductorZero π ψ) (hm : (Ideal.span {π}).IsMaximal)
    (hnu : ¬IsUnit π) (hc : 0 < c) (hf : IsSiegelSection π c χ f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hi : Integrable (siegelIntegrand ψ C (fun X => f (bigCell X))) μ) :
    ramifiedSeries μ ψ C f = periodSum hψ C f (cutoff h c e) := by
  refine integral_eq_of_eventually (IsFractionRing.injective O F) hψ.ne hl hden hi ?_
  filter_upwards [Filter.eventually_ge_atTop (cutoff h c e)] with d hd
  exact (truncatedSeries_eq (r := d) hl hv hψ C hf.mul_unipotent).trans
    (periodSum_stable hψ hm hnu hc hf hb he hd)

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.HaarTranslation
public import RamifiedSiegelSeries.HaarRegular

/-!
# Absolute convergence of the two integrals

In the open-cell model periodicity follows from the level law, both for
the original section and for its right translates. Thus only the decay on
denominator shells has to be checked to apply the geometric bound.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix

variable {n c r : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {ψ : AddChar F ℂ}
    [IsFractionRing O F] [MeasurableSpace F] [MeasurableAdd F] [MeasurableMul F]
    [∀ r, Fintype (Level π r)]

theorem measurable_intertwiningKernel
    (hl : MeasurableSet (haarLattice O F n))
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    (hπ : π ≠ 0) (hf : RamifiedSection π c χ f) (A : Sym n O) :
    Measurable (intertwiningKernel f (bigCell (fractionSym F π r A))) := by
  have hp := (map_ne_zero_iff (algebraMap O F) (IsFractionRing.injective O F)).mpr hπ
  refine measurable_of_scaled_period (IsFractionRing.injective O F) hπ hl hden
    (mul_ne_zero (pow_ne_zero r hp) (mul_ne_zero (pow_ne_zero r hp) (pow_ne_zero c hp)))
    (f := fun Y => f (bigCell Y * bigCell (fractionSym F π r A))) ?_
  intro X Y D he
  rw [mul_smul, mul_smul] at he
  exact hf.kernel_period hp A D Y X he

theorem measurable_siegelIntegrand
    (hl : MeasurableSet (haarLattice O F n))
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    (hψ : ConductorZero π ψ) (hf : RamifiedSection π c χ f)
    (C : Matrix (Fin n) (Fin n) O) :
    Measurable (siegelIntegrand ψ C (fun X => f (bigCell X))) := by
  refine measurable_of_scaled_period (IsFractionRing.injective O F) hψ.ne hl hden
    (one_ne_zero (α := F)) (f := fun X => f (bigCell X) *
      ψ (-pair (C.map (algebraMap O F)) X.val)) ?_
  intro X Y D he
  rw [one_smul] at he
  have hp : pair (C.map (algebraMap O F)) X.val = pair (C.map (algebraMap O F)) Y.val +
      algebraMap O F (pair C D.val) := by
    simp only [pair, he, Matrix.add_apply, integralSym, Matrix.map_apply, mul_add,
      Finset.sum_add_distrib, map_sum, map_mul]
  rw [← bigCell_mul_unipotent Y _ _ he, hf.toSiegel.mul_unipotent, hp, neg_add, ← map_neg,
    AddChar.map_add_eq_mul, hψ.1, mul_one]

variable [IsDomain O] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem intertwiningKernel_integrable
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    (hπ : π ≠ 0) (hf : RamifiedSection π c χ f) (A : Sym n O)
    (hb : ShellBound π (intertwiningKernel f (bigCell (fractionSym F π r A)))) :
    Integrable (intertwiningKernel f (bigCell (fractionSym F π r A))) μ :=
  integrable_of_shellBound (IsFractionRing.injective O F) hπ hl hv hden
    (measurable_intertwiningKernel hl hden hπ hf A).aestronglyMeasurable hb

theorem siegelIntegrand_integrable
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    (hψ : ConductorZero π ψ) (hf : RamifiedSection π c χ f)
    (C : Matrix (Fin n) (Fin n) O)
    (hb : ShellBound π (fun y => f (bigCell ((symEntryEquiv n F).symm y)))) :
    Integrable (siegelIntegrand ψ C (fun X => f (bigCell X))) μ := by
  refine integrable_of_shellBound (IsFractionRing.injective O F) hψ.ne hl hv hden
    (measurable_siegelIntegrand hl hden hψ hf C).aestronglyMeasurable ?_
  obtain ⟨M, a, hM, ha, hq, hbound⟩ := hb
  refine ⟨M, a, hM, ha, hq, fun r x hx hy => ?_⟩
  simp only [siegelIntegrand, norm_mul, hψ.norm hden, mul_one]
  exact hbound r x hx hy

end RamifiedSiegelSeries.Local

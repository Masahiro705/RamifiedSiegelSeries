module

public import RamifiedSiegelSeries.CardSym
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The singular symmetric matrices form a Haar null set

Translate by scalar matrices. For each fixed symmetric matrix, the
exceptional scalars are the roots of a monic polynomial. Fubini then
exhibits a single translate on which the singular locus is null, and
translation invariance removes that translate.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Local

open Matrix MeasureTheory

variable {F : Type*} [Field F] [MeasurableSpace F] {n : ℕ}

/-- Scalar shifts avoid the singular locus outside a finite exceptional set. -/
theorem ae_scalar_add_det_ne_zero (ν : Measure F) [NullSingletonClass ν]
    (A : Matrix (Fin n) (Fin n) F) : ∀ᵐ t ∂ν, (scalar (Fin n) t + A).det ≠ 0 := by
  rw [ae_iff]
  have h := Polynomial.finite_setOfPred_isRoot (-A).charpoly_monic.ne_zero
  refine (h.subset fun t ht => ?_).measure_zero ν
  change (¬ (scalar (Fin n) t + A).det ≠ 0) at ht
  change (-A).charpoly.eval t = 0
  rw [eval_charpoly, sub_neg_eq_add]
  exact not_not.mp ht

variable [MeasurableAdd₂ F] [MeasurableMul₂ F]

theorem measurable_scalar_add_det :
    Measurable fun z : (Sym2 (Fin n) → F) × F =>
      (scalar (Fin n) z.2 + ((symEntryEquiv n F).symm z.1).val).det := by
  simp only [det_apply']
  refine Finset.measurable_fun_sum _ fun σ _ =>
    Measurable.const_mul (Finset.measurable_fun_prod _ fun i _ => ?_) _
  change Measurable fun z : (Sym2 (Fin n) → F) × F =>
    scalar (Fin n) z.2 (σ i) i + z.1 s(σ i, i)
  refine Measurable.add ?_ ((measurable_pi_apply _).comp measurable_fst)
  by_cases h : σ i = i
  · simpa only [scalar_apply, h, diagonal_apply_eq] using
      (measurable_snd : Measurable fun z : (Sym2 (Fin n) → F) × F => z.2)
  · simp only [scalar_apply, diagonal_apply_ne _ h]
    exact measurable_const

/-- The auxiliary measure on the field need only be nonzero and vanish on
singletons. An additive Haar measure on a nondiscrete local field suffices. -/
theorem ae_isUnit_sym [MeasurableSingletonClass F]
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (μ : Measure (Sym2 (Fin n) → F)) [SFinite μ] [μ.IsAddLeftInvariant] :
    ∀ᵐ x ∂μ, IsUnit ((symEntryEquiv n F).symm x).val := by
  have hm : MeasurableSet {z : (Sym2 (Fin n) → F) × F |
      (scalar (Fin n) z.2 + ((symEntryEquiv n F).symm z.1).val).det ≠ 0} :=
    ((measurableSet_singleton (0 : F)).preimage measurable_scalar_add_det).compl
  have hae : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      (scalar (Fin n) t + ((symEntryEquiv n F).symm x).val).det ≠ 0 := by
    rw [← Measure.ae_ae_comm hm]
    exact Filter.Eventually.of_forall fun x => ae_scalar_add_det_ne_zero ν _
  have : (ae ν).NeBot := ae_neBot.mpr (NeZero.ne _)
  obtain ⟨t, ht⟩ := hae.exists
  let Z := symEntryEquiv n F ⟨scalar (Fin n) t, by rw [scalar_apply]; exact isSymm_diagonal _⟩
  have hz (x : Sym2 (Fin n) → F) : ((symEntryEquiv n F).symm (Z + x)).val =
      scalar (Fin n) t + ((symEntryEquiv n F).symm x).val := by
    ext i j
    rfl
  rw [ae_iff, ← measure_preimage_add μ Z]
  change μ {x | ¬ IsUnit ((symEntryEquiv n F).symm (Z+x)).val} = 0
  rw [← ae_iff]
  exact ht.mono fun x hx => by
    rwa [hz, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.HaarPartition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Complex.Basic

/-!
# Integrating on the fractional lattice

Translation invariance and the volume-one normalization give each residue
cell mass one. Integrability on the ball follows from the finite partition,
without requiring measurability of the integrand outside the ball.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory
open scoped ENNReal

variable {ι O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [MeasurableSpace F] [MeasurableAdd F] {π : O} {r : ℕ}

theorem residueCell_measurable (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (integralVectors O F ι)) (s : ι → Level π r) :
    MeasurableSet (residueCell F π r s) := by
  obtain ⟨z, hz⟩ := residueCell_translate hι hπ s
  rw [hz]
  exact hl.preimage (measurable_const_add z)

theorem residueCell_volume (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (μ : Measure (ι → F)) [μ.IsAddLeftInvariant] (s : ι → Level π r) :
    μ (residueCell F π r s) = μ (integralVectors O F ι) := by
  obtain ⟨z, hz⟩ := residueCell_translate hι hπ s
  rw [hz, measure_preimage_add]

variable [Fintype ι] [Fintype (Level π r)]

theorem fractionalVectors_measurable (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (integralVectors O F ι)) :
    MeasurableSet (fractionalVectors F π r ι) := by
  classical
  rw [fractionalVectors_eq_iUnion]
  exact MeasurableSet.iUnion (residueCell_measurable hι hπ hl)

theorem integral_fractionalVectors [DecidableEq ι] (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    {μ : Measure (ι → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (integralVectors O F ι)) (hv : μ (integralVectors O F ι) = 1)
    {f : (ι → F) → ℂ} {w : (ι → Level π r) → ℂ}
    (hf : ∀ s, Set.EqOn f (fun _ => w s) (residueCell F π r s)) :
    IntegrableOn f (fractionalVectors F π r ι) μ ∧
    (∫ x in fractionalVectors F π r ι, f x ∂μ) = ∑ s, w s := by
  have hmeas := residueCell_measurable (r := r) hι hπ hl
  have hvol (s : ι → Level π r) : μ (residueCell F π r s) = 1 :=
    (residueCell_volume hι hπ μ s).trans hv
  have hint (s : ι → Level π r) : IntegrableOn f (residueCell F π r s) μ :=
    (integrableOn_const (C := w s) (μ := μ) (s := residueCell F π r s)
      (by rw [hvol]; exact ENNReal.one_ne_top) eNorm_ne_top).congr_fun (hf s).symm (hmeas s)
  rw [fractionalVectors_eq_iUnion]
  refine ⟨integrableOn_finite_iUnion.mpr hint, ?_⟩
  rw [integral_iUnion_fintype hmeas (residueCell_disjoint hι π r) hint]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [setIntegral_congr_fun (hmeas s) (hf s), setIntegral_const, Measure.real, hvol,
    ENNReal.toReal_one, one_smul]

end RamifiedSiegelSeries.Local

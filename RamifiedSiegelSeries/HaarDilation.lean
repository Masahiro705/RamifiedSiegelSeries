module

public import RamifiedSiegelSeries.HaarMeasure
public import RamifiedSiegelSeries.LevelCard
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Dilation of Haar measure

Uniqueness for σ-finite translation-invariant measures identifies the
Jacobian with the mass of the inverse image of the unit lattice.
Multiplication by a unit preserves this lattice, hence also the measure.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Local

open MeasureTheory
open scoped ENNReal

variable {ι O F : Type*} [CommRing O] [Field F] [Algebra O F] [MeasurableSpace F]
  [MeasurableMul F] {a : F}

def dilate (ι : Type*) (ha : a ≠ 0) : (ι → F) ≃ᵐ (ι → F) where
  toFun := fun y i => a * y i
  invFun := fun y i => a⁻¹ * y i
  left_inv y := funext fun i => inv_mul_cancel_left₀ ha (y i)
  right_inv y := funext fun i => mul_inv_cancel_left₀ ha (y i)
  measurable_toFun := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  measurable_invFun := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _

@[simp] theorem dilate_apply (ha : a ≠ 0) (y : ι → F) (i : ι) :
    dilate ι ha y i = a * y i := rfl

variable [MeasurableAdd₂ F] {μ : Measure (ι → F)} [μ.IsAddLeftInvariant]

theorem dilate_leftInvariant (μ : Measure (ι → F)) [μ.IsAddLeftInvariant] (ha : a ≠ 0) :
    (μ.map (dilate ι ha)).IsAddLeftInvariant := by
  refine ⟨fun g => ?_⟩
  let e := dilate ι ha
  have he : (g + ·) ∘ e = e ∘ (e.symm g + ·) := by
    ext y i
    change g i + a * y i = a * (a⁻¹ * g i + y i)
    rw [mul_add, mul_inv_cancel_left₀ ha]
  change Measure.map _ (μ.map e) = μ.map e
  rw [Measure.map_map (measurable_const_add _) e.measurable, he,
    ← Measure.map_map e.measurable (measurable_const_add _), map_add_left_eq_self]

variable [SigmaFinite μ]

theorem map_dilate (hl : MeasurableSet (integralVectors O F ι))
    (hv : μ (integralVectors O F ι) = 1) (ha : a ≠ 0) :
    μ.map (dilate ι ha) = μ ((dilate ι ha) ⁻¹' integralVectors O F ι) • μ := by
  have : SigmaFinite (μ.map (dilate ι ha)) := (dilate ι ha).sigmaFinite_map
  have := dilate_leftInvariant μ ha
  have : MeasurableNeg F := ⟨by simpa using (measurable_id.const_mul (-1 : F))⟩
  have hm := measure_eq_sub_vadd (μ.map (dilate ι ha)) μ
    (hv.trans_ne one_ne_zero) (hv.trans_ne ENNReal.one_ne_top)
  rwa [hv, div_one, Measure.map_apply (dilate ι ha).measurable hl] at hm

theorem integral_dilate (hl : MeasurableSet (integralVectors O F ι))
    (hv : μ (integralVectors O F ι) = 1) (ha : a ≠ 0) (f : (ι → F) → ℂ) :
    (∫ y, f (dilate ι ha y) ∂μ) =
      μ.real ((dilate ι ha) ⁻¹' integralVectors O F ι) • ∫ y, f y ∂μ := by
  rw [← integral_map_equiv, map_dilate hl hv, integral_smul_measure]
  rfl

omit [MeasurableAdd₂ F] [MeasurableSpace F] [MeasurableMul F] in
theorem mem_integral_unit (u : Oˣ) (y : F) :
    algebraMap O F (u : O) * y ∈ Set.range (algebraMap O F) ↔
    y ∈ Set.range (algebraMap O F) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨↑u⁻¹ * b, ?_⟩
    rw [map_mul, hb, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨b,rfl⟩
    exact ⟨_, map_mul _ _ _⟩

theorem map_unit_dilate (hl : MeasurableSet (integralVectors O F ι))
    (hv : μ (integralVectors O F ι) = 1) (u : Oˣ) :
    μ.map (dilate ι (u.isUnit.map (algebraMap O F)).ne_zero) = μ := by
  have h : dilate ι (u.isUnit.map (algebraMap O F)).ne_zero ⁻¹' integralVectors O F ι =
      integralVectors O F ι := by
    ext y
    exact forall_congr' fun i => mem_integral_unit u (y i)
  rw [map_dilate hl hv, h, hv, one_smul]

theorem unit_twist_vanish (hl : MeasurableSet (integralVectors O F ι))
    (hv : μ (integralVectors O F ι) = 1) (u : Oˣ) {b : ℂ} (hb : b ≠ 1)
    (f : (ι → F) → ℂ) (hf : ∀ y, f (fun i => algebraMap O F (u : O) * y i) = b * f y) :
    (∫ y, f y ∂μ) = 0 := by
  have hk : (∫ y, b * f y ∂μ) = ∫ y, f y ∂μ := by
    simp_rw [← hf]
    exact (integral_map_equiv (μ := μ) (dilate ι (u.isUnit.map (algebraMap O F)).ne_zero)
      f).symm.trans (by rw [map_unit_dilate hl hv])
  rw [integral_const_mul] at hk
  exact (mul_eq_zero.mp (show (b - 1) * (∫ y, f y ∂μ) = 0 by
    rw [sub_mul, one_mul, hk, sub_self])).resolve_left (sub_ne_zero.mpr hb)

end RamifiedSiegelSeries.Local

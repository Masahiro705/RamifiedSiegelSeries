module

public import RamifiedSiegelSeries.Conductor
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Existence of an additive character of conductor zero

The class of `π⁻¹` in `F/O` is nonzero. Separate it by a character
to the rational circle, then embed the rational circle in the complex
unit circle. No completeness or finite residue field is required.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

private def ratCircleReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples 1) (AddSubgroup.zmultiples 1)
    (Rat.castHom ℝ).toAddMonoidHom (by
      apply AddSubgroup.zmultiples_le.mpr
      change (Rat.castHom ℝ) 1 ∈ AddSubgroup.zmultiples (1 : ℝ)
      rw [map_one]
      exact AddSubgroup.mem_zmultiples 1)

private theorem ratCircleReal_eq_zero {x : AddCircle (1 : ℚ)} (hx : ratCircleReal x = 0) :
    x = 0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  change ((y : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hx
  rw [zsmul_one] at hn
  apply (AddCircle.coe_eq_zero_iff _).mpr
  exact ⟨n,by rw [zsmul_one]; exact_mod_cast hn⟩

/-- Additive complex characters separate points from subgroups. -/
theorem exists_addChar_separating {A : Type*} [AddCommGroup A] (U : AddSubgroup A)
    {z : A} (hz : z ∉ U) :
    ∃ ψ : AddChar A ℂ, (∀ t ∈ U, ψ t = 1) ∧ ψ z ≠ 1 := by
  let p := QuotientAddGroup.mk' U
  have h : p z ≠ 0 := fun e => hz ((QuotientAddGroup.eq_zero_iff _).mp e)
  obtain ⟨c,hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h
  let ψ : AddChar A ℂ :=
    { toFun := fun x => (AddCircle.toCircle (ratCircleReal (c (p x))) : ℂ)
      map_zero_eq_one' := by rw [map_zero, map_zero, map_zero, AddCircle.toCircle_zero, Circle.coe_one]
      map_add_eq_mul' := by
        intro a b
        rw [map_add, map_add, map_add, AddCircle.toCircle_add, Circle.coe_mul] }
  refine ⟨ψ, ?_, ?_⟩
  · intro t ht
    have ht' : p t = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ht
    change (AddCircle.toCircle (ratCircleReal (c (p t))) : ℂ) = 1
    rw [ht', map_zero, map_zero, AddCircle.toCircle_zero, Circle.coe_one]
  · intro he
    apply hc
    apply ratCircleReal_eq_zero
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Circle.coe_injective he

theorem exists_conductorZero {O : Type*} [CommRing O] [IsDomain O]
    (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F] {π : O} (hp : Irreducible π) :
    ∃ ψ : AddChar F ℂ, ConductorZero π ψ := by
  let U := (algebraMap O F).toAddMonoidHom.range
  have hx : (algebraMap O F π)⁻¹ ∉ U := by
    rintro ⟨a,ha⟩
    change algebraMap O F a = _ at ha
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    refine ⟨a, IsFractionRing.injective O F ?_⟩
    rw [map_one, map_mul, ha, mul_inv_cancel₀
      ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero)]
  obtain ⟨ψ,hψ,hn⟩ := exists_addChar_separating U hx
  exact ⟨ψ, fun a => hψ _ ⟨a,rfl⟩, 1, by rwa [map_one, mul_one]⟩

end RamifiedSiegelSeries.Local

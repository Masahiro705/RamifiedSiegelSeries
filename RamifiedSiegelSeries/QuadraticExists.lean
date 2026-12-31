module

public import RamifiedSiegelSeries.SectionGauss
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# A tamely ramified quadratic character

Remove the power of the chosen uniformizer and project the remaining
unit to the residue field. Composition with the quadratic character of
that finite field gives the ramified character taking value one at π.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}

theorem unitPart_dvd (hp : Irreducible π) (a : O) :
    π ^ (addVal O a).toNat ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible ha hp
  rw [addVal_def' u hp n, ENat.toNat_natCast]
  exact dvd_mul_left _ _

def unitPart (hp : Irreducible π) (a : O) := (unitPart_dvd hp a).choose

theorem unitPart_apply (hp : Irreducible π) (u : Oˣ) (n : ℕ) :
    unitPart hp (u * π^n) = u := by
  have h := (unitPart_dvd hp (u * π^n)).choose_spec
  change _ = _ * unitPart hp _ at h
  rw [addVal_def' u hp n, ENat.toNat_natCast] at h
  exact mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) (h.symm.trans (mul_comm _ _))

theorem unitPart_zero (hp : Irreducible π) : unitPart hp 0 = 0 := by
  have h := (unitPart_dvd hp 0).choose_spec
  change _ = _ * unitPart hp _ at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hp.ne_zero)

/-- The unit part of an integral element, extended by zero at zero. -/
def integralUnitPart (hp : Irreducible π) : O →*₀ O where
  toFun := unitPart hp
  map_zero' := unitPart_zero hp
  map_one' := by simpa using unitPart_apply hp 1 0
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha, unitPart_zero]
    by_cases hb : b = 0
    · simp [hb, unitPart_zero]
    obtain ⟨r,u,rfl⟩ := eq_unit_mul_pow_irreducible ha hp
    obtain ⟨s,v,rfl⟩ := eq_unit_mul_pow_irreducible hb hp
    rw [unitPart_apply, unitPart_apply,
      show ↑u * π^r * (↑v * π^s) = ↑(u*v) * π^(r+s) by
        rw [Units.val_mul, pow_add, mul_mul_mul_comm],
      unitPart_apply, Units.val_mul]

theorem integralUnitPart_apply (hp : Irreducible π) (u : Oˣ) (n : ℕ) :
    integralUnitPart hp (u * π^n) = u := unitPart_apply hp u n

theorem integralUnitPart_unit (hp : Irreducible π) (x : nonZeroDivisors O) :
    IsUnit (integralUnitPart hp x) := by
  obtain ⟨r,u,h⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero x.2) hp
  rw [h, integralUnitPart_apply]
  exact u.isUnit

variable (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]

/-- The unit part on the fraction field, relative to the chosen uniformizer. -/
def fieldUnitPart (hp : Irreducible π) : F →*₀ O :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors O) F).lift₀
    (integralUnitPart hp) (integralUnitPart_unit hp)

theorem fieldUnitPart_apply (hp : Irreducible π) (a : O) :
    fieldUnitPart F hp (algebraMap O F a) = integralUnitPart hp a :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors O) F).lift_eq
    (g := (integralUnitPart hp).toMonoidHom) (integralUnitPart_unit hp) a

theorem fieldUnitPart_unit (hp : Irreducible π) {a : O} (ha : IsUnit a) :
    fieldUnitPart F hp (algebraMap O F a) = a := by
  obtain ⟨u,rfl⟩ := ha
  rw [fieldUnitPart_apply]
  simpa using integralUnitPart_apply hp u 0

theorem fieldUnitPart_pi (hp : Irreducible π) :
    fieldUnitPart F hp (algebraMap O F π) = 1 := by
  rw [fieldUnitPart_apply]
  simpa using integralUnitPart_apply hp 1 1

theorem exists_tameQuadratic [Finite (Level π 1)] (hp : Irreducible π) (h2 : IsUnit (2 : O)) :
    ∃ ω : F → ℂ, TameQuadratic π ω ∧ (∀ x, x ≠ 0 → ω x ^ 2 = 1) ∧
      ω (algebraMap O F π) = 1 := by
  classical
  let : (Ideal.span {π ^ 1}).IsMaximal := by
    rw [pow_one, ← hp.maximalIdeal_eq]
    infer_instance
  let : Field (Level π 1) := Ideal.Quotient.field _
  let := Fintype.ofFinite (Level π 1)
  have hchar : ringChar (Level π 1) ≠ 2 := by
    intro h
    apply (h2.map (residue π 1)).ne_zero
    rw [map_ofNat]
    simpa only [h, Nat.cast_ofNat] using (ringChar.Nat.cast_ringChar (R := Level π 1))
  let ω : F → ℂ := fun x => quadraticChar (Level π 1) (residue π 1 (fieldUnitPart F hp x))
  have hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1 := by
    intro x hx
    have hu := ((isUnit_iff_ne_zero.mpr hx).map (fieldUnitPart F hp)).map (residue π 1)
    dsimp [ω]
    exact_mod_cast quadraticChar_sq_one hu.ne_zero
  refine ⟨ω, ⟨?_, ?_, ?_, ?_⟩, hsq, ?_⟩
  · intro x y
    simp only [ω, map_mul, Int.cast_mul]
  · intro t ht
    have he : residue π 1 t = 1 := by
      rw [← map_one (residue π 1), residue_eq_iff, pow_one]
      exact ht
    have hu := unit_of_first_ne hp (he ▸ one_ne_zero : residue π 1 t ≠ 0)
    simp [ω, fieldUnitPart_unit F hp hu, he]
  · intro t ht
    exact hsq _ (ht.map (algebraMap O F)).ne_zero
  · obtain ⟨v,hv⟩ := quadraticChar_exists_neg_one' hchar
    obtain ⟨a,ha⟩ := residue_surjective π 1 (v : Level π 1)
    have hu := unit_of_first_ne hp (ha.symm ▸ v.ne_zero : residue π 1 a ≠ 0)
    refine ⟨a,hu,?_⟩
    dsimp [ω]
    rw [fieldUnitPart_unit F hp hu, ha, hv]
    norm_num
  · simp [ω, fieldUnitPart_pi]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.HaarScalar

/-!
# Normalized inverse absolute value on a discrete valuation field

The multiplicative function `a ↦ q ^ v(a)`, extended by zero at zero,
descends to fractions by the universal property of the localization.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open IsDiscreteValuationRing
open scoped Classical

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

def integralInverseNorm (π : O) : O →*₀ ℝ where
  toFun a := if a = 0 then 0 else (Nat.card (Level π 1) : ℝ) ^ (addVal O a).toNat
  map_zero' := by simp
  map_one' := by simp [addVal_eq_zero_iff.mpr isUnit_one]
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, addVal_mul,
      ENat.toNat_add (mt addVal_eq_top_iff.mp ha) (mt addVal_eq_top_iff.mp hb), pow_add]

theorem integralInverseNorm_apply (π : O) {a : O} (ha : a ≠ 0) :
    integralInverseNorm π a = (Nat.card (Level π 1) : ℝ) ^ (addVal O a).toNat := by
  simp [integralInverseNorm, ha]

theorem integralInverseNorm_unit (π : O) [Finite (Level π 1)] (a : nonZeroDivisors O) :
    IsUnit (integralInverseNorm π a) := by
  rw [integralInverseNorm_apply π (nonZeroDivisors.ne_zero a.2), isUnit_iff_ne_zero]
  exact pow_ne_zero _ (by exact_mod_cast Nat.card_pos.ne')

/-- The normalized inverse absolute value as a map of multiplicative monoids. -/
def inverseNorm (π : O) [Finite (Level π 1)] (F : Type*) [Field F] [Algebra O F]
    [IsFractionRing O F] : F →*₀ ℝ :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors O) F).lift₀
    (integralInverseNorm π) (integralInverseNorm_unit π)

variable {π : O} [Finite (Level π 1)] (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]

theorem inverseNorm_integral (a : O) :
    inverseNorm π F (algebraMap O F a) = integralInverseNorm π a :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors O) F).lift_eq
    (g := (integralInverseNorm π).toMonoidHom) (integralInverseNorm_unit π) a

theorem inverseNorm_spec (hp : Irreducible π) : InverseNorm π (inverseNorm π F) := by
  refine ⟨map_mul _, ?_, ?_⟩
  · intro a ha
    rw [inverseNorm_integral, integralInverseNorm_apply π ha.ne_zero, addVal_eq_zero_iff.mpr ha,
      ENat.toNat_zero, pow_zero]
  · rw [inverseNorm_integral, integralInverseNorm_apply π hp.ne_zero, addVal_uniformizer hp,
      ENat.toNat_one, pow_one]

end RamifiedSiegelSeries.Local

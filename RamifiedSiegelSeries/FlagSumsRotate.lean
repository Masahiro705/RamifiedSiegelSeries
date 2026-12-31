module

public import RamifiedSiegelSeries.GlobalFlagsExchange

/-! # Changing the integral basis of the primitive row in a flag -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix EisensteinSeries
open scoped MatrixGroups UpperHalfPlane

def rotate (γ : SL(2,ℤ)) : Equiv.Perm Prim where
  toFun t := ⟨t.val ᵥ* γ, by simpa using vecMul_SL2_mem_gammaSet t.property γ⟩
  invFun t := ⟨t.val ᵥ* ↑(γ⁻¹), by simpa using vecMul_SL2_mem_gammaSet t.property γ⁻¹⟩
  left_inv t := by
    ext
    simp_rw [vecMul_vecMul,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
      SpecialLinearGroup.coe_one,vecMul_one]
  right_inv t := by
    ext
    simp_rw [vecMul_vecMul,← SpecialLinearGroup.coe_mul,inv_mul_cancel,
      SpecialLinearGroup.coe_one,vecMul_one]

theorem rotate_val (γ : SL(2,ℤ)) (t : Prim) : (rotate γ t).val = t.val ᵥ* γ := rfl

theorem primitive_rotate (γ : SL(2,ℤ)) (z : ℍ) (w : Elliptic.Coord → ℂ) (s : ℂ) :
    Elliptic.primitiveSum (γ⁻¹ • z) w s =
      ∑' t : Prim, w (t.val ᵥ* γ) * Elliptic.term z s t.val := by
  unfold Elliptic.primitiveSum
  rw [← (rotate γ).tsum_eq]
  refine tsum_congr fun t => ?_
  rw [rotate_val,Elliptic.term,Elliptic.term,Elliptic.height_smul,vecMul_vecMul,
    ← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,vecMul_one]

end RamifiedSiegelSeries.Spherical.Flag

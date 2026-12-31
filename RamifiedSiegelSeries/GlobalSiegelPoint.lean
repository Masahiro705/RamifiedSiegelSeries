module

public import Mathlib.Analysis.Matrix.Order
public import RamifiedSiegelSeries.GlobalMetric
public import RamifiedSiegelSeries.GlobalHeckeSlash
public import RamifiedSiegelSeries.SectionRamified

/-!
# The Siegel upper half space and its real symplectic section

A point records its real symmetric part and its positive definite
imaginary part. The positive square root of the latter gives a canonical
symplectic lift, including in degree zero.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix
open scoped MatrixOrder

structure SiegelPoint (n : ℕ) where
  X : Local.Sym n ℝ
  Y : Matrix (Fin n) (Fin n) ℝ
  pos : Y.PosDef

namespace SiegelPoint
variable {n : ℕ} (z : SiegelPoint n)

def Z : GlobalHecke.Point n :=
  Complex.ofRealHom.mapMatrix z.X.val + Complex.I • Complex.ofRealHom.mapMatrix z.Y

def T := CFC.sqrt z.Y

theorem T_sq : z.T * z.T = z.Y := by
  rw [← sq,T,CFC.sq_sqrt _ z.pos.posSemidef.nonneg]

theorem T_symm : z.Tᵀ = z.T :=
  (CFC.sqrt_nonneg z.Y).posSemidef.isHermitian.isSymm.eq

theorem T_unit : IsUnit z.T :=
  (IsStrictlyPositive.sqrt _ z.pos.isStrictlyPositive).isUnit

theorem T_det : IsUnit z.T.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp z.T_unit

theorem T_mul_inv : z.T * z.T⁻¹ = 1 := Matrix.mul_nonsing_inv _ z.T_det

theorem inv_mul_T : z.T⁻¹ * z.T = 1 := Matrix.nonsing_inv_mul _ z.T_det

theorem inv_symm : z.T⁻¹ᵀ = z.T⁻¹ := by rw [transpose_nonsing_inv,z.T_symm]

def lift : Sp n ℝ :=
  ⟨fromBlocks z.T (z.X.val*z.T⁻¹) 0 z.T⁻¹, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp only [transpose_zero,Matrix.mul_zero,Matrix.zero_mul,transpose_mul,z.X.property.eq,
      z.T_symm,z.inv_symm,z.T_mul_inv,sub_zero,Matrix.mul_assoc,and_self]⟩

theorem lift_val : z.lift.val = fromBlocks z.T (z.X.val*z.T⁻¹) 0 z.T⁻¹ := rfl

theorem Z_symm : z.Zᵀ = z.Z := by
  simp only [Z,RingHom.mapMatrix_apply,transpose_add,transpose_smul,← transpose_map,
    z.X.property.eq,z.pos.isHermitian.isSymm.eq]

end SiegelPoint
end RamifiedSiegelSeries.Spherical

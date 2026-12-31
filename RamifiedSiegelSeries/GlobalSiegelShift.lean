module

public import RamifiedSiegelSeries.GlobalSiegelPoint
public import RamifiedSiegelSeries.GlobalCompareHecke

/-! # Symmetric Hecke translates on Siegel upper half space -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Local GlobalHecke
open scoped MatrixOrder

variable {n p : ℕ} [Fact p.Prime] (z : SiegelPoint n) (S : Sym n (ZMod p))

def shift : SiegelPoint n where
  X := ⟨(p:ℝ)⁻¹ • (z.X.val + (Int.castRingHom ℝ).mapMatrix (liftSym S).val), by
    rw [Matrix.IsSymm,transpose_smul,transpose_add,z.X.property.eq,RingHom.mapMatrix_apply,
      ← transpose_map,(liftSym S).property.eq]⟩
  Y := (p:ℝ)⁻¹ • z.Y
  pos := z.pos.smul (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p)))

theorem shift_Z : (z.shift S).Z = GlobalHecke.shift z.Z S := by
  ext i j
  simp [shift,Z,GlobalHecke.shift,emb]
  ring

theorem shift_T : (z.shift S).T = (Real.sqrt p)⁻¹ • z.T := by
  have hh : z.T.PosSemidef := (CFC.sqrt_nonneg z.Y).posSemidef
  have hp := hh.smul (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ)))
  apply (CFC.sqrt_eq_iff _ _ (z.shift S).pos.posSemidef.nonneg hp.nonneg).mpr
  rw [Matrix.smul_mul,Matrix.mul_smul,z.T_sq,smul_smul,← sq,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg p)]
  rfl

theorem shift_T_inv : (z.shift S).T⁻¹ = Real.sqrt p • z.T⁻¹ := by
  have hp : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p))
  rw [shift_T]
  let _ := invertibleOfNonzero (inv_pos.mpr hp).ne'
  rw [Matrix.inv_smul _ _ z.T_det,invOf_eq_inv,inv_inv]

theorem shift_lift_eq : (z.shift S).lift = (heckePair S).real*z.lift := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hs : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr hp
  have e : (Real.sqrt p)⁻¹ * (p:ℝ) = Real.sqrt p := by
    conv_lhs => rhs; rw [← Real.sq_sqrt hp.le,sq]
    exact inv_mul_cancel_left₀ hs.ne' _
  have e' : (p:ℝ)⁻¹ * Real.sqrt p = (Real.sqrt p)⁻¹ := by
    rw [← e,← mul_assoc,mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul,e]
  apply Subtype.ext
  change (z.shift S).lift.val =
    ((Real.sqrt p)⁻¹ • (Int.castRingHom ℝ).mapMatrix (representative S)) * z.lift.val
  rw [lift_val,lift_val,shift_T_inv,shift_T,representative,RingHom.mapMatrix_apply,
    fromBlocks_map,Comparison.cast_scale,Int.cast_natCast]
  simp only [← RingHom.mapMatrix_apply,map_one,map_zero,Matrix.smul_mul,fromBlocks_multiply,Matrix.one_mul,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,smul_zero,smul_smul,e,fromBlocks_smul]
  rw [show (z.shift S).X.val = (p:ℝ)⁻¹ • (z.X.val +
    (Int.castRingHom ℝ).mapMatrix (liftSym S).val) from rfl,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    e',Matrix.add_mul,smul_add]

theorem shift_lift :
    ∃ k : Sp n ℝ, k.val*k.valᵀ=1 ∧ (z.shift S).lift = ((heckePair S).real*z.lift)*k :=
  ⟨1,by change (1 : Spherical.Mat n ℝ) * (1 : Spherical.Mat n ℝ)ᵀ = 1; simp,
    by rw [mul_one,z.shift_lift_eq]⟩

end RamifiedSiegelSeries.Spherical.SiegelPoint

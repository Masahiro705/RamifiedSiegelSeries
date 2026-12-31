module

public import RamifiedSiegelSeries.GlobalSiegelPoint
public import RamifiedSiegelSeries.GlobalGroup
public import RamifiedSiegelSeries.WeylPivot

/-!
# The Gram determinant and the classical automorphy factor

For every real symplectic matrix, the Gram matrix of its lower rows
is (D+iC)(D+iC)*. At a point Z the factor D+iC must be multiplied
on the right by the positive square root of Im Z.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Complex
variable {n : ℕ} (z : SiegelPoint n) (δ : Sp n ℤ)

def jac (g : Sp n ℝ) : GlobalHecke.Point n :=
  ofRealHom.mapMatrix g.val.toBlocks₂₂ + I • ofRealHom.mapMatrix g.val.toBlocks₂₁

private theorem adj_real (A : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealHom.mapMatrix A)ᴴ = ofRealHom.mapMatrix Aᵀ := by
  ext
  simp

theorem jac_gram (g : Sp n ℝ) :
    jac g * (jac g)ᴴ = ofRealHom.mapMatrix
      (g.val.toBlocks₂₁ * g.val.toBlocks₂₁ᵀ + g.val.toBlocks₂₂ * g.val.toBlocks₂₂ᵀ) := by
  have h := (Local.symplectic_bottom
    (show fromBlocks g.val.toBlocks₁₁ g.val.toBlocks₁₂ g.val.toBlocks₂₁ g.val.toBlocks₂₂ ∈
      Sp n ℝ by rw [fromBlocks_toBlocks]; exact g.property)).1
  simp only [jac,conjTranspose_add,conjTranspose_smul,adj_real,star_def,conj_I,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,
    neg_mul,I_mul_I,neg_neg,one_smul,← map_mul,h,map_add]
  rw [neg_smul]
  abel

theorem jac_bot :
    jac (realSp δ * z.lift) * ofRealHom.mapMatrix z.T = GlobalHecke.bot δ.val z.Z := by
  have hc (A : Matrix (Fin n) (Fin n) ℤ) :
      ofRealHom.mapMatrix ((Int.castRingHom ℝ).mapMatrix A) =
        GlobalHecke.emb.mapMatrix A := by ext; simp [GlobalHecke.emb]
  let C := (realSp δ).val.toBlocks₂₁
  let D := (realSp δ).val.toBlocks₂₂
  have hC : ofRealHom.mapMatrix C = GlobalHecke.emb.mapMatrix δ.val.toBlocks₂₁ :=
    hc δ.val.toBlocks₂₁
  have hD : ofRealHom.mapMatrix D = GlobalHecke.emb.mapMatrix δ.val.toBlocks₂₂ :=
    hc δ.val.toBlocks₂₂
  have hm : (realSp δ * z.lift).val =
      fromBlocks (realSp δ).val.toBlocks₁₁ (realSp δ).val.toBlocks₁₂ C D *
        fromBlocks z.T (z.X.val*z.T⁻¹) 0 z.T⁻¹ := by
    unfold C D
    rw [fromBlocks_toBlocks]
    rfl
  rw [jac,hm,fromBlocks_multiply,toBlocks_fromBlocks₂₂,toBlocks_fromBlocks₂₁,
    Matrix.mul_zero,add_zero,Matrix.add_mul,Matrix.smul_mul,← map_mul,← map_mul,
    Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,z.inv_mul_T,Matrix.mul_one,
    Matrix.mul_assoc,z.inv_mul_T,Matrix.mul_one,Matrix.mul_assoc,z.T_sq,
    GlobalHecke.bot,Z,Matrix.mul_add,Matrix.mul_smul,map_add,map_mul,map_mul,hC,hD]
  abel

theorem volSq_det :
    volSq δ z.lift * z.Y.det = normSq (GlobalHecke.bot δ.val z.Z).det := by
  let g := realSp δ * z.lift
  have h : lower δ z.lift = fromCols g.val.toBlocks₂₁ g.val.toBlocks₂₂ :=
    (fromCols_toCols (lower δ z.lift)).symm
  have hh : (volSq δ z.lift:ℂ) = (jac g).det * star (jac g).det := by
    rw [volSq,h,transpose_fromCols,fromCols_mul_fromRows,← det_conjTranspose,← det_mul,jac_gram,
      ← RingHom.map_det]
    rfl
  apply ofReal_injective
  rw [ofReal_mul,hh,← z.jac_bot δ,det_mul,← RingHom.map_det,← z.T_sq,det_mul,
    ofReal_mul,← mul_conj]
  change _ = ((jac g).det * (z.T.det:ℂ)) * (starRingEnd ℂ) ((jac g).det * (z.T.det:ℂ))
  rw [map_mul,conj_ofReal,star_def]
  ring

theorem bot_ne : (GlobalHecke.bot δ.val z.Z).det ≠ 0 := by
  have h := mul_pos (volSq_pos z.lift δ) z.pos.det_pos
  rw [z.volSq_det] at h
  exact normSq_pos.mp h

theorem volSq_formula :
    volSq δ z.lift = ‖(GlobalHecke.bot δ.val z.Z).det‖^2 / z.Y.det := by
  rw [eq_div_iff z.pos.det_pos.ne',volSq_det,normSq_eq_norm_sq]

theorem classical_term (s : ℂ) :
    (volSq δ z.lift:ℂ)^(-s) =
      (z.Y.det:ℂ)^s / (‖(GlobalHecke.bot δ.val z.Z).det‖:ℂ)^(2*s) := by
  have hp := norm_pos_iff.mpr (z.bot_ne δ)
  rw [volSq_formula,ofReal_div,div_cpow_ofReal_nonneg (sq_nonneg _) z.pos.det_pos.le,
    cpow_neg,cpow_neg,inv_div_inv]
  have h := cpow_mul_ofReal_nonneg hp.le 2 s
  rw [ofReal_ofNat,Real.rpow_two] at h
  rw [h]

end RamifiedSiegelSeries.Spherical.SiegelPoint

module

public import RamifiedSiegelSeries.GlobalSiegelAction
public import RamifiedSiegelSeries.GlobalCompareFricke

/-!
# Classical automorphy, the imaginary determinant and the Fricke point

The matrix automorphy factor satisfies the cocycle identity before taking
determinants. Its squared determinant norm is the ratio of determinants
of the two imaginary parts.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Complex

variable {n : ℕ} (z : SiegelPoint n) (g h : Sp n ℝ)

theorem act_mul_denominator :
    (z.act g).Z * z.denominator g = z.numerator g := by
  rw [denominator_eq,numerator_eq,← Matrix.mul_assoc,act,project_jac]

theorem denominator_cocycle :
    z.denominator (g*h) = (z.act h).denominator g * z.denominator h := by
  have hm : (g*h).val =
      fromBlocks g.val.toBlocks₁₁ g.val.toBlocks₁₂ g.val.toBlocks₂₁ g.val.toBlocks₂₂ *
      fromBlocks h.val.toBlocks₁₁ h.val.toBlocks₁₂ h.val.toBlocks₂₁ h.val.toBlocks₂₂ := by
    rw [fromBlocks_toBlocks,fromBlocks_toBlocks]; rfl
  rw [denominator,hm,fromBlocks_multiply,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,
    denominator,Matrix.add_mul (ofRealHom.mapMatrix g.val.toBlocks₂₁ * _),
    Matrix.mul_assoc (ofRealHom.mapMatrix g.val.toBlocks₂₁),act_mul_denominator]
  simp only [numerator,denominator,map_mul,map_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

theorem determinant_cocycle :
    (z.denominator (g*h)).det = ((z.act h).denominator g).det * (z.denominator h).det := by
  rw [denominator_cocycle,det_mul]

theorem bot_cocycle (δ γ : Sp n ℤ) :
    GlobalHecke.bot (δ.val*γ.val) z.Z =
      GlobalHecke.bot δ.val (GlobalHecke.action γ.val z.Z) * GlobalHecke.bot γ.val z.Z := by
  have hm : realSp (δ*γ) = realSp δ * realSp γ := by
    refine Subtype.ext ?_
    exact map_mul (Int.castRingHom ℝ).mapMatrix δ.val γ.val
  change GlobalHecke.bot (δ*γ).val _ = _
  rw [← jac_bot,← denominator_eq,hm,denominator_cocycle,denominator_eq,denominator_eq,
    jac_bot,jac_bot,act_Z]

theorem gram_det :
    (gram g).toBlocks₂₂.det = normSq (jac g).det := by
  apply ofReal_injective
  rw [← mul_conj,← star_def,← det_conjTranspose,← det_mul,jac_bottom,← RingHom.map_det]
  rfl

theorem denominator_det :
    normSq (z.denominator g).det = (gram (g*z.lift)).toBlocks₂₂.det * z.Y.det := by
  apply ofReal_injective
  rw [denominator_eq,det_mul,← RingHom.map_det,← z.T_sq,det_mul,gram_det,ofReal_mul,
    ofReal_mul,← mul_conj,← mul_conj]
  change ((jac (g*z.lift)).det * (z.T.det:ℂ)) *
    (starRingEnd ℂ) ((jac (g*z.lift)).det * (z.T.det:ℂ)) = _
  rw [map_mul,conj_ofReal]
  ring

theorem act_det :
    (z.act g).Y.det = z.Y.det / ‖(z.denominator g).det‖^2 := by
  change (gram (g*z.lift)).toBlocks₂₂⁻¹.det = _
  have hg := (gram_pos₂₂ (g*z.lift)).det_pos
  have hy := z.pos.det_pos
  rw [← normSq_eq_norm_sq,denominator_det,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  field_simp

theorem act_det_integral (δ : Sp n ℤ) :
    (z.act (realSp δ)).Y.det = z.Y.det / ‖(GlobalHecke.bot δ.val z.Z).det‖^2 := by
  rw [act_det,denominator_eq,jac_bot]

variable (p : ℕ) [Fact p.Prime]

theorem act_fricke :
    (z.act (frickePair p n).real).Z = - ((p:ℂ) • z.Z)⁻¹ := by
  have hr : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p))
  have hR : ((Real.sqrt p)⁻¹:ℂ) ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr hr.ne')
  have hm : (frickePair p n).real.val = (Real.sqrt p)⁻¹ •
      fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-((p:ℝ) • 1)) 0 := by
    change (Real.sqrt p)⁻¹ • (Int.castRingHom ℝ).mapMatrix
      (fromBlocks 0 1 (-((p:ℤ) • 1)) 0) = _
    rw [RingHom.mapMatrix_apply,fromBlocks_map,Matrix.map_neg (Int.castRingHom ℝ) (map_neg _),
      Comparison.cast_scale,Int.cast_natCast]
    simp only [← RingHom.mapMatrix_apply,map_zero,map_one]
  have hs (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
      ofRealHom.mapMatrix (a • A) = (a:ℂ) • ofRealHom.mapMatrix A :=
    Matrix.map_smulₛₗ ofRealHom ofRealHom a (fun _ => map_mul ofRealHom _ _) A
  have h := z.act_mul_denominator (frickePair p n).real
  rw [denominator,numerator,hm,fromBlocks_smul,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,
    toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,smul_zero,map_zero,Matrix.zero_mul,
    add_zero,zero_add,hs,hs,map_neg,hs,map_one,ofReal_inv,ofReal_natCast,Matrix.smul_mul,
    Matrix.neg_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_neg] at h
  have ht := MulAction.injective₀ hR h
  rw [← neg_neg (z.act (frickePair p n).real).Z,Matrix.inv_eq_left_inv (by rw [neg_mul]; exact ht)]

end RamifiedSiegelSeries.Spherical.SiegelPoint

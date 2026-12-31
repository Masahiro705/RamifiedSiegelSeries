module

public import RamifiedSiegelSeries.GlobalSiegelProject
public import RamifiedSiegelSeries.GlobalSiegelDenominator

/-!
# The real symplectic action on Siegel upper half space

The projection of a product is the fractional linear action. This
identification proves that the denominator is invertible and that
the image remains in Siegel upper half space for every degree.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Complex

variable {n : ℕ} (z : SiegelPoint n) (g : Sp n ℝ)

def num (g : Sp n ℝ) : GlobalHecke.Point n :=
  ofRealHom.mapMatrix g.val.toBlocks₁₂ + I • ofRealHom.mapMatrix g.val.toBlocks₁₁

theorem jac_bottom :
    jac g * (jac g)ᴴ = ofRealHom.mapMatrix (gram g).toBlocks₂₂ := by
  rw [jac_gram,gram,← fromBlocks_toBlocks g.val]
  simp only [fromBlocks_transpose,fromBlocks_multiply,toBlocks_fromBlocks₂₂,toBlocks_fromBlocks₂₁]

theorem jac_units : IsUnit (jac g) ∧ IsUnit (jac g)ᴴ := by
  have h := (gram_pos₂₂ g).isUnit.map ofRealHom.mapMatrix
  rw [← jac_bottom,Matrix.isUnit_iff_isUnit_det,det_mul,IsUnit.mul_iff] at h
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr h.1,(Matrix.isUnit_iff_isUnit_det _).mpr h.2⟩

theorem num_jac :
    num g * (jac g)ᴴ = ofRealHom.mapMatrix (gram g).toBlocks₁₂ + I • 1 := by
  have adj (A : Matrix (Fin n) (Fin n) ℝ) :
      (ofRealHom.mapMatrix A)ᴴ = ofRealHom.mapMatrix Aᵀ := by ext; simp
  have ht := (Local.symplectic_bottom
    (show fromBlocks g.val.toBlocks₁₁ g.val.toBlocks₁₂ g.val.toBlocks₂₁ g.val.toBlocks₂₂ ∈
      Sp n ℝ by rw [fromBlocks_toBlocks]; exact g.property)).2
  have hm : (gram g).toBlocks₁₂ =
      g.val.toBlocks₁₁ * g.val.toBlocks₂₁ᵀ + g.val.toBlocks₁₂ * g.val.toBlocks₂₂ᵀ := by
    rw [gram,← fromBlocks_toBlocks g.val]
    simp only [fromBlocks_transpose,fromBlocks_multiply,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂]
  have h := congrArg ofRealHom.mapMatrix ht
  rw [map_sub,map_one] at h
  simp only [num,jac,conjTranspose_add,conjTranspose_smul,adj,star_def,conj_I,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,
    neg_mul,I_mul_I,neg_neg,one_smul,← map_mul,hm,map_add]
  rw [neg_smul,← h,smul_sub]
  abel

theorem project_jac : (project g).Z * jac g = num g := by
  apply (jac_units g).2.mul_left_inj.mp
  rw [Matrix.mul_assoc,jac_bottom,num_jac,Z,project,Matrix.add_mul,Matrix.smul_mul,
    ← map_mul,← map_mul,Matrix.nonsing_inv_mul_cancel_right _ _ (gram_unit₂₂ g),
    Matrix.nonsing_inv_mul _ (gram_unit₂₂ g),map_one]

def denominator (z : SiegelPoint n) (g : Sp n ℝ) : GlobalHecke.Point n :=
  ofRealHom.mapMatrix g.val.toBlocks₂₁ * z.Z + ofRealHom.mapMatrix g.val.toBlocks₂₂

def numerator (z : SiegelPoint n) (g : Sp n ℝ) : GlobalHecke.Point n :=
  ofRealHom.mapMatrix g.val.toBlocks₁₁ * z.Z + ofRealHom.mapMatrix g.val.toBlocks₁₂

private theorem lift_product :
    (g * z.lift).val =
      fromBlocks g.val.toBlocks₁₁ g.val.toBlocks₁₂ g.val.toBlocks₂₁ g.val.toBlocks₂₂ *
        fromBlocks z.T (z.X.val*z.T⁻¹) 0 z.T⁻¹ := by
  rw [fromBlocks_toBlocks]
  rfl

private theorem pair_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealHom.mapMatrix (A*(z.X.val*z.T⁻¹) + B*z.T⁻¹) +
      I • ofRealHom.mapMatrix (A*z.T+B*0)) * ofRealHom.mapMatrix z.T =
    ofRealHom.mapMatrix A * z.Z + ofRealHom.mapMatrix B := by
  rw [Matrix.mul_zero,add_zero,Matrix.add_mul,Matrix.smul_mul,← map_mul,← map_mul,
    Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,z.inv_mul_T,Matrix.mul_one,
    Matrix.mul_assoc,z.inv_mul_T,Matrix.mul_one,Matrix.mul_assoc,z.T_sq,
    Z,Matrix.mul_add,Matrix.mul_smul,map_add,map_mul,map_mul]
  abel

theorem denominator_eq :
    z.denominator g = jac (g*z.lift) * ofRealHom.mapMatrix z.T := by
  rw [jac,lift_product,fromBlocks_multiply,toBlocks_fromBlocks₂₂,toBlocks_fromBlocks₂₁,
    pair_mul,denominator]

theorem numerator_eq :
    z.numerator g = num (g*z.lift) * ofRealHom.mapMatrix z.T := by
  rw [num,lift_product,fromBlocks_multiply,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₁₁,
    pair_mul,numerator]

theorem denominator_unit : IsUnit (z.denominator g) := by
  rw [denominator_eq]
  exact (jac_units _).1.mul (z.T_unit.map ofRealHom.mapMatrix)

theorem act_fractional : (z.act g).Z = z.numerator g * (z.denominator g)⁻¹ := by
  have hh : (z.act g).Z * z.denominator g = z.numerator g := by
    rw [denominator_eq,numerator_eq,← Matrix.mul_assoc,act,project_jac]
  rw [← hh,Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (z.denominator_unit g))]

theorem act_Z (δ : Sp n ℤ) :
    (z.act (realSp δ)).Z = GlobalHecke.action δ.val z.Z := by
  have hc (A : Matrix (Fin n) (Fin n) ℤ) :
      ofRealHom.mapMatrix ((Int.castRingHom ℝ).mapMatrix A) =
        GlobalHecke.emb.mapMatrix A := by ext; simp [GlobalHecke.emb]
  have h : z.numerator (realSp δ) = GlobalHecke.top δ.val z.Z := by
    rw [GlobalHecke.top,← hc,← hc]
    rfl
  rw [act_fractional,h,denominator_eq,jac_bot,GlobalHecke.action]

end RamifiedSiegelSeries.Spherical.SiegelPoint

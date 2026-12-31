module

public import RamifiedSiegelSeries.GlobalSiegelPoint

/-!
# The symmetric space projection of a real symplectic matrix

For H = g gᵀ write B and D for its upper and lower right blocks.
The point represented by g has real part B D⁻¹ and imaginary part D⁻¹.
The pair of blocks already determines H, so two lifts of the same
point differ on the right by a symplectic orthogonal matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix

variable {n : ℕ} (g : Sp n ℝ)

def gram (g : Sp n ℝ) : Mat n ℝ := g.val * g.valᵀ

theorem gram_mem : gram g ∈ Sp n ℝ :=
  (symplecticGroup (Fin n) ℝ).mul_mem g.property
    (SymplecticGroup.transpose_mem g.property)

theorem gram_pos : (gram g).PosDef := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (SymplecticGroup.symplectic_det g.property)
  simpa [gram,star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr (PosDef.one (R := ℝ))

theorem gram_symm : (gram g)ᵀ = gram g := by rw [gram,transpose_mul,transpose_transpose]

theorem gram_symm₁₂ : (gram g).toBlocks₁₂ᵀ = (gram g).toBlocks₂₁ := by
  change (gram g)ᵀ.toBlocks₂₁ = _
  rw [gram_symm]

theorem gram_pos₂₂ : (gram g).toBlocks₂₂.PosDef :=
  (gram_pos g).submatrix (e := Sum.inr) Sum.inr_injective

theorem gram_unit₂₂ : IsUnit (gram g).toBlocks₂₂.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (gram_pos₂₂ g).isUnit

theorem gram_blocks :
    (gram g).toBlocks₁₂ᵀ * (gram g).toBlocks₂₂ =
      (gram g).toBlocks₂₂ᵀ * (gram g).toBlocks₁₂ ∧
    (gram g).toBlocks₁₁ᵀ * (gram g).toBlocks₂₂ -
      (gram g).toBlocks₂₁ᵀ * (gram g).toBlocks₁₂ = 1 := by
  have h := gram_mem g
  rw [← fromBlocks_toBlocks (gram g),SymplecticGroup.fromBlocks_mem_iff] at h
  exact h.2

theorem real_part_symm :
    ((gram g).toBlocks₁₂ * (gram g).toBlocks₂₂⁻¹).IsSymm := by
  have h := (gram_blocks g).1
  have he := (gram_pos₂₂ g).isHermitian.isSymm.eq
  have hu := gram_unit₂₂ g
  rw [he] at h
  rw [Matrix.IsSymm,transpose_mul,transpose_nonsing_inv,he]
  calc
    _ = (gram g).toBlocks₂₂⁻¹ * ((gram g).toBlocks₁₂ᵀ *
          (gram g).toBlocks₂₂) * (gram g).toBlocks₂₂⁻¹ := by
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    _ = _ := by rw [h,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]

def project : SiegelPoint n where
  X := ⟨(gram g).toBlocks₁₂ * (gram g).toBlocks₂₂⁻¹,real_part_symm g⟩
  Y := (gram g).toBlocks₂₂⁻¹
  pos := (gram_pos₂₂ g).inv

private theorem gram_ext (h : Sp n ℝ)
    (hb : (gram g).toBlocks₁₂ = (gram h).toBlocks₁₂)
    (hd : (gram g).toBlocks₂₂ = (gram h).toBlocks₂₂) : gram g = gram h := by
  have hc : (gram g).toBlocks₂₁ = (gram h).toBlocks₂₁ := by
    rw [← gram_symm₁₂,← gram_symm₁₂,hb]
  have hg := (gram_blocks g).2
  rw [hb,hc,hd] at hg
  have he := sub_left_injective (hg.trans (gram_blocks h).2.symm)
  have ha := congrArg (· * (gram h).toBlocks₂₂⁻¹) he
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (gram_unit₂₂ h),
    Matrix.mul_nonsing_inv_cancel_right _ _ (gram_unit₂₂ h)] at ha
  rw [← fromBlocks_toBlocks (gram g),transpose_injective ha,hb,hc,hd,fromBlocks_toBlocks]

variable (z : SiegelPoint n)

theorem gram_lift₂₂ : (gram z.lift).toBlocks₂₂ = z.Y⁻¹ := by
  rw [gram,z.lift_val,fromBlocks_transpose,fromBlocks_multiply,toBlocks_fromBlocks₂₂,
    Matrix.zero_mul,zero_add,z.inv_symm,← z.T_sq,Matrix.mul_inv_rev]

theorem gram_lift₁₂ : (gram z.lift).toBlocks₁₂ = z.X.val * z.Y⁻¹ := by
  rw [gram,z.lift_val,fromBlocks_transpose,fromBlocks_multiply,toBlocks_fromBlocks₁₂,
    transpose_zero,Matrix.mul_zero,zero_add,z.inv_symm,Matrix.mul_assoc,
    ← z.T_sq,Matrix.mul_inv_rev]

theorem project_gram : gram (project g).lift = gram g := by
  apply gram_ext
  · rw [gram_lift₁₂,project,Matrix.nonsing_inv_nonsing_inv _ (gram_unit₂₂ g),
      Matrix.nonsing_inv_mul_cancel_right _ _ (gram_unit₂₂ g)]
  · rw [gram_lift₂₂,project,Matrix.nonsing_inv_nonsing_inv _ (gram_unit₂₂ g)]

theorem project_lift : project z.lift = z := by
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp z.pos.isUnit
  have hy : (project z.lift).Y = z.Y := by
    change (gram z.lift).toBlocks₂₂⁻¹ = _
    rw [gram_lift₂₂,Matrix.nonsing_inv_nonsing_inv _ hi]
  have hx : (project z.lift).X = z.X := by
    apply Subtype.ext
    change (gram z.lift).toBlocks₁₂ * (project z.lift).Y = _
    rw [hy,gram_lift₁₂,Matrix.nonsing_inv_mul_cancel_right _ _ hi]
  exact (show ∀ w : SiegelPoint n, w.X = z.X → w.Y = z.Y → w = z from by
    cases z; rintro ⟨_,_,_⟩; simp_all) _ hx hy

def act (z : SiegelPoint n) (g : Sp n ℝ) := project (g*z.lift)

theorem project_factor (x : Sp n ℝ) :
    ∃ k : Sp n ℝ, k.val*k.valᵀ = 1 ∧ (project x).lift = x*k := by
  refine ⟨x⁻¹*(project x).lift,?_,by rw [mul_inv_cancel_left]⟩
  change ((x⁻¹).val * (project x).lift.val) * ((x⁻¹).val * (project x).lift.val)ᵀ = 1
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (project x).lift.val,
    ← gram,project_gram,gram,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have he : (x⁻¹).val * x.val = 1 := congrArg Subtype.val (inv_mul_cancel x)
  rw [he,Matrix.one_mul,← transpose_mul,he,transpose_one]

theorem act_lift : ∃ k : Sp n ℝ, k.val*k.valᵀ=1 ∧ (z.act g).lift = (g*z.lift)*k :=
  project_factor (g*z.lift)

theorem act_one : z.act (1 : Sp n ℝ) = z := by rw [act,one_mul,project_lift]

theorem act_mul (h : Sp n ℝ) : z.act (g*h) = (z.act h).act g := by
  have he (a b : Sp n ℝ) : gram (a*b) = a.val * gram b * a.valᵀ := by
    change (a.val*b.val)*(a.val*b.val)ᵀ = _
    rw [transpose_mul,gram,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have hh : gram ((g*h)*z.lift) = gram (g*(z.act h).lift) := by
    rw [mul_assoc,he,he g,act,project_gram]
  change project ((g*h)*z.lift) = project (g*(z.act h).lift)
  rw [project,project]
  simp only [hh]

end RamifiedSiegelSeries.Spherical.SiegelPoint

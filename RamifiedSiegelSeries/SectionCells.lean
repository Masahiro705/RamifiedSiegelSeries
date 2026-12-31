module

public import RamifiedSiegelSeries.SectionRamified

/-! # Integral and inverse-integral cells in every degree

For an invertible symmetric matrix with inverse in the lower level
subgroup the open-cell value is the character times the value at 1.
The translated kernel has affine argument XYX − X on the same cell.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n c : ℕ} {O : Type*} [CommRing O] {π : O}
    {F : Type*} [Field F] [Algebra O F] {χ : F → ℂ} {f : Block n F → ℂ}

def symZero (n : ℕ) (F : Type*) [Field F] : Sym n F := ⟨0, transpose_zero⟩

def kernelArgument (X Y : Sym n F) : Sym n F := symSub (congruence X.val Y) X

@[simp] theorem kernelArgument_val (X Y : Sym n F) :
    (kernelArgument X Y).val = X.val * Y.val * X.val - X.val := by
  simp [kernelArgument, congruence, X.property.eq]

theorem bigCell_kernel_factor (X Y : Sym n F) (hx : IsUnit X.val) :
    bigCell Y * bigCell X = levi X.val⁻¹ * bigCell (kernelArgument X Y) *
      fromBlocks 1 0 X.val⁻¹ 1 := by
  have hd := (isUnit_iff_isUnit_det _).mp hx
  have h₁ := mul_nonsing_inv _ hd
  have h₂ := nonsing_inv_mul _ hd
  have hi : X.val⁻¹⁻¹ = X.val := inv_eq_right_inv h₂
  simp only [levi, bigCell, fromBlocks_multiply, kernelArgument_val, hi, X.property.eq,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, Matrix.mul_sub]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul]
  simp [Matrix.sub_mul, Matrix.mul_assoc, h₁, add_comm]
  rw [sub_eq_add_neg]

namespace RamifiedSection

theorem cell_integral (h : RamifiedSection π c χ f) (S : Sym n O) :
    f (bigCell (integralSym F S)) = f (bigCell (symZero n F)) := by
  rw [← bigCell_mul_unipotent (symZero n F) (integralSym F S) (integralSym F S)
    (by simp [symZero]), h.toSiegel.mul_unipotent]

theorem kernel_integral (h : RamifiedSection π c χ f) (S : Sym n O) (Y : Sym n F) :
    f (bigCell Y * bigCell (integralSym F S)) = f (bigCell Y * bigCell (symZero n F)) := by
  rw [← bigCell_mul_unipotent (symZero n F) (integralSym F S) (integralSym F S)
    (by simp [symZero]), ← Matrix.mul_assoc, h.toSiegel.mul_unipotent]

theorem cell_deep (h : RamifiedSection π c χ f) (X : Sym n F) (hx : IsUnit X.val)
    (S : Sym n O) (hd : ∀ i j, π^c ∣ S.val i j) (he : integralSym F S = symInv X) :
    f (bigCell X) = χ X.val.det * f 1 := by
  have hi : X.val⁻¹ * X.val = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hx)
  have hi' : X.val * X.val⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hx)
  have hp : fromBlocks X.val⁻¹ (-1) 0 X.val ∈ symplecticGroup (Fin n) F := by
    simp [SymplecticGroup.fromBlocks_mem_iff, transpose_nonsing_inv, X.property.eq, hi]
  have hm : bigCell X = fromBlocks X.val⁻¹ (-1) 0 X.val *
      fromBlocks 1 0 (integralSym F S).val 1 := by
    simp [bigCell, fromBlocks_multiply, he, hi']
  rw [hm, h.mul_lower _ _ hd]
  simpa using h.2.1 _ _ _ hp 1

theorem kernel_deep (h : RamifiedSection π c χ f) (X Y : Sym n F) (hx : IsUnit X.val)
    (S : Sym n O) (hd : ∀ i j, π^c ∣ S.val i j) (he : integralSym F S = symInv X) :
    f (bigCell Y * bigCell X) = χ (X.val.det⁻¹) * f (bigCell (kernelArgument X Y)) := by
  have hu : IsUnit X.val⁻¹ := by
    rw [isUnit_iff_isUnit_det, det_nonsing_inv, Ring.inverse_eq_inv]
    exact ((isUnit_iff_isUnit_det _).mp hx).inv
  have hl := h.mul_lower (levi X.val⁻¹ * bigCell (kernelArgument X Y)) S hd
  rw [he, symInv_val] at hl
  rw [bigCell_kernel_factor X Y hx, hl, h.toSiegel.levi_mul _ hu, det_nonsing_inv,
    Ring.inverse_eq_inv]

theorem product_small (h : RamifiedSection π c χ f) (S : Sym n O)
    (hd : ∀ i j, π^c ∣ S.val i j) :
    f (bigCell (integralSym F S) * bigCell (symZero n F)) =
      χ ((-1 : Matrix (Fin n) (Fin n) F).det) * f 1 := by
  have hp : (fromBlocks (-1) 0 0 (-1) : Block n F) ∈ symplecticGroup (Fin n) F := by
    simp [SymplecticGroup.fromBlocks_mem_iff]
  let T : Sym n O := ⟨-S.val, S.property.neg⟩
  have hm : (bigCell (integralSym F S) * bigCell (symZero n F)) =
      fromBlocks (-1) 0 0 (-1) * fromBlocks 1 0 (integralSym F T).val 1 := by
    simp [T, integralSym, bigCell, symZero, fromBlocks_multiply, Matrix.map_neg]
  rw [hm, h.mul_lower _ _ (fun i j => dvd_neg.mpr (hd i j))]
  simpa using h.2.1 _ _ _ hp 1

end RamifiedSection
end RamifiedSiegelSeries.Local

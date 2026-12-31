module

public import RamifiedSiegelSeries.Section

/-! # Open Bruhat cell factorization for the standard intertwining integral -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O : Type*} [CommRing O] {F : Type*} [Field F] [Algebra O F]

def symInv (Y : Sym n F) : Sym n F :=
  ⟨Y.val⁻¹, by rw [IsSymm, transpose_nonsing_inv, Y.property.eq]⟩

def symSub (X Y : Sym n F) : Sym n F :=
  ⟨X.val - Y.val, X.property.sub Y.property⟩

def symNeg (Y : Sym n F) : Sym n F := ⟨-Y.val, Y.property.neg⟩

@[simp] theorem symInv_val (Y : Sym n F) : (symInv Y).val = Y.val⁻¹ := rfl
@[simp] theorem symSub_val (X Y : Sym n F) : (symSub X Y).val = X.val - Y.val := rfl
@[simp] theorem symNeg_val (Y : Sym n F) : (symNeg Y).val = -Y.val := rfl

/-- No change of variables is involved. The determinant character is
evaluated at Y itself, with the convention on the lower diagonal block. -/
theorem bigCell_product (X Y : Sym n F) (hY : IsUnit Y.val) :
    bigCell Y * bigCell X =
      unipotent (symNeg (symInv Y)) * (levi Y.val * bigCell (symSub X (symInv Y))) := by
  have hd := (isUnit_iff_isUnit_det Y.val).mp hY
  have h₁ : Y.val * Y.val⁻¹ = 1 := mul_nonsing_inv _ hd
  have h₂ : Y.val⁻¹ * Y.val = 1 := nonsing_inv_mul _ hd
  simp only [bigCell, levi, unipotent, symNeg_val, symInv_val, symSub_val,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, transpose_nonsing_inv, Y.property.eq,
    Matrix.mul_sub, h₁, h₂]
  simp [sub_eq_add_neg, add_comm, Matrix.mul_add, ← Matrix.mul_assoc, h₂, add_left_comm]

theorem IsSiegelSection.bigCell_mul_bigCell {π : O} {c : ℕ} {χ : F → ℂ} {f : Block n F → ℂ}
    (h : IsSiegelSection π c χ f) (X Y : Sym n F) (hY : IsUnit Y.val) :
    f (bigCell Y * bigCell X) = χ Y.val.det * f (bigCell (symSub X (symInv Y))) := by
  rw [bigCell_product X Y hY, h.unipotent_mul, h.levi_mul _ hY]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.SectionCells
public import RamifiedSiegelSeries.SectionDVR

/-! # The two rank-one ramified cell values and translated kernels

At conductor one the integral and inverse-integral charts cover the
whole field. All formulas use the lower-right determinant convention.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]
    {χ : F → ℂ} {f : Block 1 F → ℂ}

@[simp] theorem symOne_zero : symOne (0 : F) = symZero 1 F := rfl

@[simp] theorem symOne_det (x : F) : (symOne x).val.det = x := by
  rw [det_fin_one, symOne_apply]

theorem symOne_unit {x : F} (hx : x ≠ 0) : IsUnit (symOne x).val := by
  rw [isUnit_iff_isUnit_det, symOne_det, isUnit_iff_ne_zero]
  exact hx

theorem symOne_inv {x : F} (hx : x ≠ 0) : symInv (symOne x) = symOne x⁻¹ := by
  apply Subtype.ext
  rw [symInv_val]
  apply inv_eq_right_inv
  refine Matrix.ext fun i j => ?_
  rw [Subsingleton.elim j i, Matrix.mul_apply, Fin.sum_univ_one, symOne_apply, symOne_apply,
    mul_inv_cancel₀ hx, Matrix.one_apply_eq]

theorem symOne_argument (x y : F) :
    kernelArgument (symOne x) (symOne y) = symOne (x^2*y - x) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  simp only [kernelArgument_val, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, symOne_apply]
  ring

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

namespace RamifiedSection

theorem one_outside (h : RamifiedSection π 1 χ f) (hp : Irreducible π) {x : F}
    (hx : x ∉ Set.range (algebraMap O F)) :
    f (bigCell (symOne x)) = χ x * f 1 := by
  have h0 : x ≠ 0 := fun e => hx ⟨0, by rw [map_zero, e]⟩
  obtain ⟨a,ha,he⟩ := inv_in_maximal hp hx
  rw [h.cell_deep _ (symOne_unit h0) (symOne a) (fun _ _ => by simp [ha])
    (by rw [symOne_inv h0, ← he]; rfl), symOne_det]

theorem one_cell (h : RamifiedSection π 1 χ f) (hp : Irreducible π) (x : F) :
    f (bigCell (symOne x)) =
      if x ∈ Set.range (algebraMap O F) then f (bigCell (symOne 0)) else χ x * f 1 := by
  split
  · rename_i hx
    obtain ⟨a,rfl⟩ := hx
    exact h.cell_integral (symOne a)
  · exact h.one_outside hp ‹_›

theorem one_kernel (h : RamifiedSection π 1 χ f) (hp : Irreducible π) {x : F}
    (hx : x ∉ Set.range (algebraMap O F)) (y : F) :
    f (bigCell (symOne y) * bigCell (symOne x)) =
      χ (x⁻¹) * f (bigCell (symOne (x^2 * y - x))) := by
  have h0 : x ≠ 0 := fun e => hx ⟨0, by rw [map_zero, e]⟩
  obtain ⟨a,ha,he⟩ := inv_in_maximal hp hx
  rw [h.kernel_deep _ _ (symOne_unit h0) (symOne a) (fun _ _ => by simp [ha])
    (by rw [symOne_inv h0, ← he]; rfl), symOne_det, symOne_argument]

omit [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] in
theorem one_kernel_integral (h : RamifiedSection π 1 χ f) {x : F}
    (hx : x ∈ Set.range (algebraMap O F)) (y : F) :
    f (bigCell (symOne y) * bigCell (symOne x)) =
      f (bigCell (symOne y) * bigCell (symOne 0)) := by
  obtain ⟨a,rfl⟩ := hx
  exact h.kernel_integral (symOne a) (symOne y)

theorem one_product (h : RamifiedSection π 1 χ f) (hp : Irreducible π) (x : F) :
    f (bigCell (symOne x) * bigCell (symOne 0)) =
      if x ∈ Set.range (fun a : O => algebraMap O F (π*a)) then χ (-1) * f 1
      else χ x * f (bigCell (symOne 0)) := by
  split
  · rename_i hx
    obtain ⟨a,rfl⟩ := hx
    have he := h.product_small (symOne (π*a)) (fun _ _ => by simp)
    rw [det_fin_one, Matrix.neg_apply, Matrix.one_apply_eq] at he
    exact he
  · rename_i hx
    obtain ⟨h0,a,ha⟩ := inv_of_not_in_maximal hp hx
    have he : symSub (symOne 0) (symInv (symOne x)) = integralSym F (symOne (-a)) := by
      rw [symOne_inv h0]
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      change (0 : F) - x⁻¹ = algebraMap O F (-a)
      rw [map_neg, ha, zero_sub]
    rw [h.toSiegel.bigCell_mul_bigCell _ _ (symOne_unit h0), symOne_det, he,
      h.cell_integral, symOne_zero]

end RamifiedSection
end RamifiedSiegelSeries.Local

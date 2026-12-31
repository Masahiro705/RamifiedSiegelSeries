module

public import RamifiedSiegelSeries.GlobalFlagsExchangeDefs
public import RamifiedSiegelSeries.GlobalCompareMove

/-!
# Incidence in the oriented plane coordinates

A primitive pair gives a determinant-one basis change in the lower
frame. Conversely, equality of the oriented planes forces determinant
one, so an incident last row has primitive coordinates.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix Comparison EisensteinSeries


def Incident (v : oriented 2) (l : Line) : Prop :=
  ∃ γ : Sp 2 ℤ, plucker γ = v.val ∧ lastRow γ = l.val

theorem bezout (u : Prim) :
    ∃ a b : ℤ, a * u.val 0 + b * u.val 1 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mpr u.property.2

theorem determinant_one (u : Prim) :
    ∃ C : Sq 2, C.det = 1 ∧ ∀ i, C 1 i = u.val i := by
  obtain ⟨a,b,h⟩ := bezout u
  let C : Sq 2 := !![b,-a;u.val 0,u.val 1]
  refine ⟨C,?_,?_⟩
  · simp [C,Matrix.det_fin_two]
    linarith
  · intro i
    fin_cases i <;> rfl

theorem primitive_of_det (C : Sq 2) (hc : C.det = 1) :
    (fun i => C 1 i) ∈ gammaSet 1 1 0 := by
  refine ⟨Subsingleton.elim _ _,Int.isCoprime_iff_gcd_eq_one.mp ?_⟩
  refine ⟨-C 0 1,C 0 0,?_⟩
  rw [Matrix.det_fin_two] at hc
  linarith

theorem lower_change (δ : Sp 2 ℤ) (C : Sq 2) (hc : C.det = 1) :
    ∃ γ : Sp 2 ℤ, rows γ.val = C * rows δ.val ∧ plucker γ = plucker δ := by
  let M := C * rows δ.val
  let K := (δ⁻¹).val.submatrix id Sum.inr * C.adjugate
  have h : M * K = (1 : Sq 2) := by
    unfold M K
    rw [← Matrix.mul_assoc,Matrix.mul_assoc C,rows_right,Matrix.mul_one,mul_adjugate,
      hc,one_smul]
  have hz : M * J _ ℤ * Mᵀ = (0 : Sq 2) := by
    unfold M
    rw [transpose_mul,Matrix.mul_assoc C,← Matrix.mul_assoc _ _ Cᵀ,Matrix.mul_assoc C,
      rows_isotropic,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨γ,hγ⟩ := complete_frame M K h hz
  refine ⟨γ,hγ,?_⟩
  funext j
  change ((γ.val.submatrix Sum.inr id).submatrix id j).det = _
  rw [hγ,show M = C * rows δ.val from rfl,rows_minor,hc,one_mul]

theorem last_of_lower (γ δ : Sp 2 ℤ) {C : Sq 2} (h : rows γ.val = C * rows δ.val) :
    lastRow γ = embed δ (fun i => C 1 i) := by
  funext j
  have he := congrArg (fun M => M 1 j) h
  simpa [lastRow,rows,Matrix.mul_apply,embed,vecMul,dotProduct,Fintype.sum_sum_type] using he

theorem line_of_plane (v : oriented 2) (u : Prim) :
    ∃ l : Line, l.val = embed (liftFrame v) u.val ∧ Incident v l := by
  obtain ⟨C,hc,hu⟩ := determinant_one u
  obtain ⟨γ,hγ,he⟩ := lower_change (liftFrame v) C hc
  refine ⟨⟨lastRow γ,γ,rfl⟩,?_,γ,he.trans (liftFrame_spec v),rfl⟩
  change lastRow γ = _
  rw [last_of_lower γ _ hγ,funext hu]

theorem plane_coordinates {v : oriented 2} {l : Line} (h : Incident v l) :
    ∃ u : Prim, l.val = embed (liftFrame v) u.val := by
  obtain ⟨γ,hγ,he⟩ := h
  obtain ⟨C,hc,hC⟩ := rows_congr γ (liftFrame v) (hγ.trans (liftFrame_spec v).symm)
  exact ⟨⟨_,primitive_of_det C hc⟩,he.symm.trans (last_of_lower γ _ hC)⟩

end RamifiedSiegelSeries.Spherical.Flag

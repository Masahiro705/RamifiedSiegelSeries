module

public import RamifiedSiegelSeries.GlobalFlagsExchangePlane

/-!
# Incidence in the line coordinates

After transporting the line to the last coordinate, isotropy kills one
entry of the other lower row. Its last entry disappears upon taking the
wedge. The two remaining coordinates are primitive by the integral right
inverse of the lower rows.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix Comparison EisensteinSeries

variable (β δ : Sp 2 ℤ)

def FixLast (β : Sp 2 ℤ) : Prop := lastRow β = lastRow 1

def pairRow (β : Sp 2 ℤ) : Elliptic.Coord :=
  ![β.val (.inr 0) (.inl 0),β.val (.inr 0) (.inr 0)]

def basicRows (x : Elliptic.Coord) : Frame 2 :=
  Matrix.of (fun i => if i = 0 then Sum.elim ![x 0,0] ![x 1,0] else Sum.elim ![0,0] ![0,1])

theorem basic_complete (u : Prim) :
    ∃ β : Sp 2 ℤ, FixLast β ∧ pairRow β = u.val := by
  obtain ⟨a,b,h⟩ := bezout u
  have hk : basicRows u.val * (basicRows ![a,b])ᵀ = (1 : Sq 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basicRows,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
        Function.swap]
    linarith
  have hz : basicRows u.val * J _ ℤ * (basicRows u.val)ᵀ = (0 : Sq 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basicRows,J,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
        Matrix.one_apply,Function.swap]
    ring
  obtain ⟨γ,hγ⟩ := complete_frame _ _ hk hz
  refine ⟨γ,?_,?_⟩
  · funext j
    have e := congrArg (fun M => M 1 j) hγ
    change γ.val (.inr 1) j = (1 : Mat 2 ℤ) (.inr 1) j
    change γ.val (.inr 1) j = _ at e
    rw [e]
    rcases j with j|j <;> fin_cases j <;> simp [basicRows,Matrix.one_apply]
  · have e (j : Ix 2) : γ.val (.inr 0) j = basicRows u.val 0 j :=
      congrArg (fun M => M 0 j) hγ
    funext i
    fin_cases i <;> simp [pairRow,e,basicRows]

theorem last_mul (γ δ : Sp 2 ℤ) :
    lastRow (γ*δ) = lastRow γ ᵥ* δ.val := by
  funext j
  change (γ.val * δ.val) (.inr 1) j = _
  rfl

theorem last_mul_eq (γ δ : Sp 2 ℤ) (h : lastRow γ = lastRow δ) :
    FixLast (γ*δ⁻¹) := by
  unfold FixLast
  rw [last_mul,h,← last_mul,mul_inv_cancel]

variable {β} (hb : FixLast β)
include hb

theorem last_fixed : lastRow (β*δ) = lastRow δ := by
  rw [last_mul,hb,← last_mul,one_mul]

theorem fixed_entry (j : Ix 2) :
    β.val (.inr 1) j = (1 : Mat 2 ℤ) (.inr 1) j :=
  congrFun hb j

theorem perpendicular : β.val (.inr 0) (.inl 1) = 0 := by
  have h := congrArg (fun M => M 0 1) (rows_isotropic β)
  simpa [rows,J,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
    Matrix.one_apply,fixed_entry hb] using h

theorem pair_primitive : pairRow β ∈ gammaSet 1 1 0 := by
  have h := congrArg (fun M => M 0 0) (rows_right β)
  have h' := congrArg (fun M => M 1 0) (rows_right β)
  have he : (β⁻¹).val (.inr 1) (.inr 0) = 0 := by
    simpa [rows,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
      Matrix.one_apply,fixed_entry hb] using h'
  refine ⟨Subsingleton.elim _ _,Int.isCoprime_iff_gcd_eq_one.mp ?_⟩
  refine ⟨(β⁻¹).val (.inl 0) (.inr 0),(β⁻¹).val (.inr 0) (.inr 0),?_⟩
  simp [rows,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,perpendicular hb,he] at h
  simp only [pairRow,cons_val_zero,cons_val_one]
  linarith

theorem other_row (j : Ix 2) :
    (β*δ).val (.inr 0) j = sideRow δ (pairRow β) j +
      β.val (.inr 0) (.inr 1) * lastRow δ j := by
  change (β.val * δ.val) (.inr 0) j = _
  simp [sideRow,pairRow,lastRow,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
    perpendicular hb,add_assoc]

theorem side_mul : plucker (β*δ) = side δ (pairRow β) := by
  funext j
  rw [plucker,det_fin_two]
  change (β*δ).val (.inr 0) (j 0) * lastRow (β*δ) (j 1) -
    (β*δ).val (.inr 0) (j 1) * lastRow (β*δ) (j 0) = _
  rw [other_row _ hb,other_row _ hb,last_fixed _ hb,side,wedge]
  ring

omit hb

theorem plane_of_line (l : Line) (u : Prim) :
    ∃ v : oriented 2, v.val = side (frame l) u.val ∧ Incident v l := by
  obtain ⟨γ,hγ,he⟩ := basic_complete u
  let δ := frame l
  refine ⟨⟨_,γ*δ,rfl⟩,?_,γ*δ,rfl,(last_fixed δ hγ).trans (frame_spec l)⟩
  change plucker (γ*δ) = _
  rw [side_mul _ hγ,he]

theorem line_coordinates {v : oriented 2} {l : Line} (h : Incident v l) :
    ∃ u : Prim, v.val = side (frame l) u.val := by
  obtain ⟨γ,hγ,he⟩ := h
  have hh := last_mul_eq γ (frame l) (he.trans (frame_spec l).symm)
  refine ⟨⟨_,pair_primitive hh⟩,?_⟩
  change v.val = side (frame l) (pairRow _)
  rw [← side_mul _ hh,inv_mul_cancel_right,hγ]

end RamifiedSiegelSeries.Spherical.Flag

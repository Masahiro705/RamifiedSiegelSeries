module

public import RamifiedSiegelSeries.FlagArithmeticSide

/-! # The Plücker equations in the integral line coordinates -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag.Arithmetic
open Matrix Local Local.PadicModel Elliptic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

open Comparison

def sideVec (p : ℕ) (l : Line) (t : Prim) : V p := fun j => (sideRow (frame l) t.val j : ZMod p)
abbrev point (l : Line) (t : Prim) : Plane := (exchange.symm (l,t)).1

lemma sideVec_eq (l : Line) (t : Prim) (j : Ix 2) :
    sideVec p l t j = lin (X p l j) (Y p l j) t := by
  simp [sideVec,sideRow,X,Y,row,lin]

lemma sideVec_isotropic (l : Line) (t : Prim) : alt (sideVec p l t) (L p l) = 0 := by
  have hx := alt_xl p l
  have hy := alt_yl p l
  unfold alt at *
  simp only [sideVec_eq,lin]
  linear_combination (t.val 0 : ZMod p)*hx + (t.val 1 : ZMod p)*hy

lemma side_minor (l : Line) (t : Prim) (i j : Ix 2) :
    wedgeMinor p (point l t) i j = arc (sideVec p l t) (L p l) i j := by
  rw [wedgeMinor,point,exchange_symm_side]
  simp [side,wedge,arc,sideVec,L,row,lastRow]

lemma side_lin (l : Line) (t : Prim) (i j : Ix 2) :
    wedgeMinor p (point l t) i j =
      lin (arc (X p l) (L p l) i j) (arc (Y p l) (L p l) i j) t := by
  rw [side_minor]
  simp only [arc,sideVec_eq,lin]
  ring

theorem side_up (l : Line) (t : Prim) :
    (C p (point l t)).det = lin (up (X p l) (L p l)) (up (Y p l) (L p l)) t := by
  rw [detC,side_lin]; rfl

theorem side_mid (l : Line) (t : Prim) (i : Fin 2) :
    mixed p (point l t) i = lin (mid (X p l) (L p l) i) (mid (Y p l) (L p l) i) t := by
  rw [mixed,side_lin]; rfl

theorem side_low (l : Line) (t : Prim) :
    (D p (point l t)).det = lin (low (X p l) (L p l)) (low (Y p l) (L p l)) t := by
  rw [detD,side_lin]; rfl

theorem vertical_det {l : Line} (hv : vertical p l) (t : Prim) :
    (C p (point l t)).det = 0 := by
  rw [detC,side_minor,arc,L_eq,L_eq,hv,hv,mul_zero,mul_zero,sub_self]

lemma C_eq_zero {l : Line} (hv : vertical p l) {t : Prim}
    (hz : ∀ i, sideVec p l t (.inl i) = 0) : C p (point l t) = 0 := by
  obtain ⟨γ,hγ,he⟩ := basic_complete t
  have hp : plucker (liftFrame (point l t)) = plucker (γ * frame l) := by
    rw [liftFrame_spec,point,exchange_symm_side,side_mul _ hγ,he]
  obtain ⟨A,_,hA⟩ := rows_congr _ _ hp
  ext i j
  have hr := congrArg (fun M => M i (.inl j)) hA
  rw [Matrix.mul_apply,Fin.sum_univ_two] at hr
  change (liftFrame (point l t)).val (.inr i) (.inl j) =
    A i 0 * (γ * frame l).val (.inr 0) (.inl j) +
    A i 1 * lastRow (γ * frame l) (.inl j) at hr
  rw [other_row _ hγ,last_fixed _ hγ,he,frame_spec] at hr
  change ((liftFrame (point l t)).val (.inr i) (.inl j) : ZMod p) = 0
  rw [hr]
  simp [hv j,show (sideRow (frame l) t.val (.inl j) : ZMod p) = 0 from hz j]

theorem vertical_zero {l : Line} (hv : vertical p l) (i : Fin 2) (hi : L p l (.inr (1-i)) ≠ 0)
    (t : Prim) (h : mixed p (point l t) i = 0) : C p (point l t) = 0 := by
  have hz (i : Fin 2) : L p l (.inl i) = 0 := (L_eq l _).trans (hv i)
  have he := sideVec_isotropic (p := p) l t
  rw [alt,hz,hz,mul_zero,mul_zero,sub_zero,sub_zero] at he
  rw [mixed,side_minor,arc,hz,mul_zero,sub_zero] at h
  have h' := (mul_eq_zero.mp h).resolve_right hi
  apply C_eq_zero hv
  fin_cases i
  · change sideVec p l t (.inl 0) = 0 at h'
    change L p l (.inr 1) ≠ 0 at hi
    rw [h',zero_mul,zero_add] at he
    intro j
    fin_cases j
    · exact h'
    · exact (mul_eq_zero.mp he).resolve_right hi
  · change sideVec p l t (.inl 1) = 0 at h'
    change L p l (.inr 0) ≠ 0 at hi
    rw [h',zero_mul,add_zero] at he
    intro j
    fin_cases j
    · exact (mul_eq_zero.mp he).resolve_right hi
    · exact h'

end RamifiedSiegelSeries.Spherical.Flag.Arithmetic

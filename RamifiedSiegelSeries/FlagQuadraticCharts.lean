module

public import RamifiedSiegelSeries.FlagQuadraticFactors
public import RamifiedSiegelSeries.FlagSumsDefs

/-! # Plane and line charts for the quadratic flag sums -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

structure Coordinates (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ) where
  h2 : p ≠ 2
  tame : TameQuadratic (p:ℤ_[p]) ω
  parity : ω (-1) = 1
  sides : ∀ l, SideSplit p ω l
  planes : ∀ P, PlaneSplit p ω P

namespace Coordinates
variable (C : Coordinates p ω) (g : Sp 2 ℝ)

def rot (l : Line) := (C.sides l).choose
def wt (l : Line) := (C.sides l).choose_spec.choose
def rotP (v : Plane) := (C.planes v).choose

def w (j : Bool) (l : Line) : ℂ :=
  if decide (vertical p l) = j then C.wt l else 0

theorem bound (j : Bool) (l : Line) : ‖C.w j l‖ ≤ 1 := by
  unfold w
  split
  · exact (C.sides l).choose_spec.choose_spec.1
  simp

include C in
theorem even : DirichletCharacter.Even (legendreChar p) :=
  even_legendre p C.tame C.parity

include C in
theorem gauss_sq : gaussFactor p ^ 2 = p := by
  rw [gaussFactor_sq p C.h2,show legendre p (-1) = 1 from C.even,one_mul]

def A (j : Bool) := lineA p g (C.w j) C.rot
def B (j : Bool) := lineB p g (C.w j) C.rot
def D := planeD p g (planeWeight p ω 1) C.rotP

def P (m i : Bool) (x y : ℂ) : ℂ :=
  let s := (x+y)/2+3/4
  let a := x-y+1/2
  let e := fun j => cleared g (planeWeight p ω j) s a
  q p (x+y) * Z (x+y) * W p x * W p y * (x-y)^2 *
    (if i then scale p m (x+y) * (e 2 + p * coeff p m * e 0)
     else gaussFactor p * middle p m (x-y) (e 1) (C.D g s a))

def R (m i : Bool) (x y : ℂ) : ℂ :=
  let s := x+1
  let b := y+1/2
  q p (x+y) * Z (x-y) * Z (x+y) * W p x *
    (if i then scale p m (x+y) * (C.A g false s b + p * coeff p m * C.B g true s b)
     else gaussFactor p * scale p m (x-y) * (C.B g false s b + coeff p m * C.A g true s b))

theorem P_swap (m i : Bool) (x y : ℂ) : C.P g m i x y = C.P g m i y x := by
  simp only [P,D,add_comm y x,show y-x+1/2 = 1-(x-y+1/2) by ring,
    cleared_reflection,planeD_reflection]
  simp only [show y-x = -(x-y) by ring,middle_neg,neg_sq]
  rw [mul_right_comm _ (W p x) (W p y)]

theorem A_flip (j : Bool) (s y : ℂ) :
    gaussFactor p * C.A g j s (-y+1/2) = q p (2*y) * p * C.B g j s (y+1/2) := by
  rw [show -y+1/2 = 1-(y+1/2) by ring,A,lineA_reflection _ _ _ _ C.h2,
    show 2*(y+1/2) = 2*y+1 by ring,← show q p (2*y+1) = (p:ℂ)^(2*y+1) from rfl,q_add,q_one]
  rfl

theorem B_flip (j : Bool) (s y : ℂ) :
    gaussFactor p * C.B g j s (-y+1/2) = q p (2*y) * C.A g j s (y+1/2) := by
  have h := C.A_flip g j s (-y)
  rw [neg_neg,show 2 * -y = -(2*y) by ring,q_neg] at h
  apply mul_left_cancel₀ (gaussFactor_ne_zero p C.h2)
  rw [← mul_assoc,← sq,C.gauss_sq,mul_left_comm (gaussFactor p) (q p (2*y)),h,
    ← mul_assoc,← mul_assoc,mul_inv_cancel₀ (q_ne p _),one_mul]

private theorem flip_aux (m : Bool) (x y : ℂ) :
    C.R g m false x (-y) = C.R g m true x y := by
  simp only [R,sub_neg_eq_add,← sub_eq_add_neg,Bool.false_eq_true,ite_false,ite_true]
  rw [mul_right_comm (gaussFactor p),mul_add (gaussFactor p),mul_left_comm (gaussFactor p)
    (coeff p m),C.A_flip,C.B_flip]
  rw [show q p (x+y) = q p (x-y)*q p (2*y) from by rw [← q_add]; congr 1; ring]
  ring

theorem R_flip (m i : Bool) (x y : ℂ) : C.R g m i x (-y) = C.R g m (!i) x y := by
  cases i
  · exact C.flip_aux g m x y
  simpa using (C.flip_aux g m x (-y)).symm

end Coordinates

end RamifiedSiegelSeries.Spherical.QuadraticTwo

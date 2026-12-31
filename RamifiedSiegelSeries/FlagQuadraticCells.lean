module

public import RamifiedSiegelSeries.FlagQuadraticCharts
public import RamifiedSiegelSeries.FlagSumsPlane

/-! # Exchange with each of the four quadratic flag cells -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

namespace Coordinates
open Matrix
variable (C : Coordinates p ω) (g : Sp 2 ℝ)

def cellA (j : Bool) (x : Line × Prim) :=
  C.w j x.1 * leftTwist p (legendre p) (x.2.val ᵥ* C.rot x.1)

def cellB (j : Bool) (x : Line × Prim) :=
  C.w j x.1 * supportedRight p (x.2.val ᵥ* C.rot x.1)

theorem cells (x : Line × Prim) :
    let P := (exchange.symm x).1
    planeWeight p ω 2 P = C.cellA false x ∧
    planeWeight p ω 1 P = C.cellB false x + C.cellA true x ∧
    planeWeight p ω 0 P = C.cellB true x := by
  rcases x with ⟨l,t⟩
  have h := (C.sides l).choose_spec.choose_spec.2 t
  simp only [cellA,cellB,leftTwist,supportedRight,w,wt,rot]
  by_cases hl : vertical p l <;> simpa [hl,mul_ite] using h

set_option maxHeartbeats 600000 in
theorem cellD (a : ℂ) (x : Line × Prim) :
    let y := exchange.symm x
    planeWeight p ω 1 y.1 * closedCell p a (y.2.val ᵥ* C.rotP y.1) =
      q p (-2*a) * C.cellB false x + C.cellA true x := by
  dsimp only
  have h := (C.planes (exchange.symm x).1).choose_spec (exchange.symm x).2
  simp only [Prod.mk.eta,Equiv.apply_symm_apply] at h
  have h' := (C.cells x).2.1
  by_cases hl : vertical p x.1
  · have hz : C.cellB false x = 0 := by simp [cellB,w,hl]
    rw [hz,zero_add] at h'
    by_cases he : planeWeight p ω 1 (exchange.symm x).1 = 0
    · simp [hz,← h',he]
    have hr := (h.2.1 he).mp hl
    unfold closedCell
    split
    · rw [hz,mul_zero,zero_add,mul_one,h']
    next hn => exact False.elim (hn hr)
  have hz : C.cellA true x = 0 := by simp [cellA,w,hl]
  rw [hz,add_zero] at h'
  by_cases he : planeWeight p ω 1 (exchange.symm x).1 = 0
  · simp [hz,← h',he]
  have hr := mt (h.2.1 he).mpr hl
  unfold closedCell
  split
  next hn => exact False.elim (hr hn)
  rw [hz,add_zero,h',mul_comm]
  rfl

def kernel (a b : ℂ) (x : Line × Prim) :=
  (vol g (exchange.symm x).1:ℂ)^(-b) * (Flag.L g x.1:ℂ)^(-a)

def Total (a b : ℂ) (f : Line × Prim → ℂ) (z : ℂ) : Prop :=
  HasSum (fun x : Line × Prim => f x * kernel g a b x) (2*z)

variable {g} {a b : ℂ}

theorem Total.add {f f' : Line × Prim → ℂ} {z z' : ℂ}
    (h : Total g a b f z) (h' : Total g a b f' z') :
    Total g a b (fun x => f x + f' x) (z+z') := by
  unfold Total at *
  simpa only [add_mul,mul_add] using h.add h'

theorem Total.smul {f : Line × Prim → ℂ} {z : ℂ} (h : Total g a b f z) (c : ℂ) :
    Total g a b (fun x => c*f x) (c*z) := by
  unfold Total at *
  rw [mul_left_comm (2:ℂ)]
  simp only [mul_assoc]
  exact h.mul_left c

theorem Total.unique {f f' : Line × Prim → ℂ} {z z' : ℂ}
    (h : Total g a b f z) (h' : Total g a b f' z') (he : ∀ x, f x = f' x) : z = z' := by
  rw [funext he] at h
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (HasSum.unique h h')

variable (g) (ha : 2 < a.re) (hb : 3/2 < b.re)

def zc (a : ℂ) := a*(1-a)*zetaFactor a

include ha hb

theorem totalA (j : Bool) :
    Total g a b (fun x => W p (b-1/2)*C.cellA j x) (C.A g j (a+b) b) := by
  simp only [Total,kernel,cellA,A,W_eq p C.even (show 1 < b.re by linarith),mul_assoc]
  simpa only [mul_assoc] using lineA_sum p g (C.w j) C.rot (C.bound j) C.h2 ha hb

theorem totalB (j : Bool) :
    Total g a b (fun x => W p (b-1/2)*C.cellB j x) (C.B g j (a+b) b) := by
  simp only [Total,kernel,cellB,B,W_eq p C.even (show 1 < b.re by linarith),mul_assoc]
  simpa only [mul_assoc] using lineB_sum p g (C.w j) C.rot (C.bound j) C.h2 ha hb

include C in
theorem totalP (i : Fin (2+1)) :
    Total g a b (fun x => zc a * planeWeight p ω i (exchange.symm x).1)
      (cleared g (planeWeight p ω i) (b+a/2) a) := by
  have ha' : 1 < a.re := by linarith
  rw [Total,cleared_eq _ _ _ (ne_zero_of_one_lt_re ha') (show a ≠ 1 by intro h; simp [h] at ha'),
    mul_left_comm (2:ℂ)]
  apply exchange.hasSum_iff.mp
  apply ((primitive_sum g _ (planeWeight_bound (.inl C.tame) i) ha hb).mul_left
    (a*(1-a))).congr_fun
  rintro ⟨v,u⟩
  simp only [kernel,Function.comp_apply,Equiv.symm_apply_apply,Flag.L,exchange_line,
    zc,zetaFactor,flagTerm,mul_assoc]

theorem totalD :
    Total g a b (fun x => zc a * (planeWeight p ω 1 (exchange.symm x).1 *
        closedCell p a ((exchange.symm x).2.val ᵥ* C.rotP (exchange.symm x).1)))
      (q p (-a) * C.D g (b+a/2) a) := by
  have hn : a*(1-a) ≠ 0 := mul_ne_zero
    (ne_zero_of_one_lt_re (by linarith)) (sub_ne_zero.mpr (by intro h; simp [← h] at ha))
  have h := (planeD_sum p g _ C.rotP (planeWeight_bound (.inl C.tame) 1) ha hb).mul_left
    (a*(1-a))
  rw [mul_div_cancel₀ _ hn] at h
  apply exchange.hasSum_iff.mp
  apply h.congr_fun
  intro x
  simp only [Function.comp_apply,kernel,Equiv.symm_apply_apply,zc,mul_assoc]

end Coordinates

end RamifiedSiegelSeries.Spherical.QuadraticTwo

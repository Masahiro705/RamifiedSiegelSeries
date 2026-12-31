module

public import RamifiedSiegelSeries.FlagQuadraticCells

/-! # Agreement of the quadratic charts on the initial chamber -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

namespace Coordinates
open Matrix
variable (C : Coordinates p ω) (g : Sp 2 ℝ)

theorem exchange_cells {a b : ℂ} (ha : 2 < a.re) (hb : 3/2 < b.re) :
    let V := W p (b-1/2)
    let e := fun j => cleared g (planeWeight p ω j) (b+a/2) a
    let A := fun i => C.A g i (a+b) b
    let B := fun i => C.B g i (a+b) b
    V * e 2 = zc a * A false ∧
    V * e 0 = zc a * B true ∧
    V * e 1 = zc a * (B false + A true) ∧
    V * C.D g (b+a/2) a = zc a * (q p (-a)*B false + q p a*A true) := by
  let V := W p (b-1/2)
  have hA := C.totalA g ha hb
  have hB := C.totalB g ha hb
  have hP := C.totalP g ha hb
  refine ⟨?_,?_,?_,?_⟩
  · refine ((hP 2).smul V).unique ((hA false).smul _) (fun x => ?_)
    rw [(C.cells x).1,mul_left_comm]
  · refine ((hP 0).smul V).unique ((hB true).smul _) (fun x => ?_)
    rw [(C.cells x).2.2,mul_left_comm]
  · refine ((hP 1).smul V).unique (((hB false).add (hA true)).smul _) (fun x => ?_)
    rw [(C.cells x).2.1,mul_left_comm,mul_add (W p _)]
  have h := ((C.totalD g ha hb).smul V).unique
    ((((hB false).smul (q p (-2*a))).add (hA true)).smul (zc a)) (by
      intro x
      rw [C.cellD a x]
      unfold V
      ring)
  dsimp only
  rw [show q p (-2*a) = q p (-a)*q p (-a) from by rw [← q_add]; congr 1; ring] at h
  apply mul_left_cancel₀ (q_ne p (-a))
  have he : q p (-a)*q p a = 1 := by rw [q_neg,inv_mul_cancel₀ (q_ne p _)]
  linear_combination h - zc a * C.A g true (a+b) b * he

omit [Fact p.Prime] in
private theorem middle_smul (m : Bool) (u r c d : ℂ) :
    middle p m u (r*c) (r*d) = r * middle p m u c d := by
  unfold middle
  split <;> ring

theorem exchange_middle (m : Bool) {a b : ℂ} (ha : 2 < a.re) (hb : 3/2 < b.re) :
    W p (b-1/2) * middle p m (a-1/2) (cleared g (planeWeight p ω 1) (b+a/2) a)
      (C.D g (b+a/2) a) = zc a * (scale p m (a-1/2) *
        (C.B g false (a+b) b + coeff p m * C.A g true (a+b) b)) := by
  obtain ⟨_,_,h,h'⟩ := C.exchange_cells g ha hb
  rw [← middle_smul,h,h',middle_smul]
  congr 1
  simpa only [sub_add_cancel] using middle_eq p m (a-1/2)
    (C.B g false (a+b) b) (C.A g true (a+b) b)

theorem overlap (m i : Bool) {x y : ℂ} (hx : 3/2 < x.re-y.re) (hy : 1 < y.re) :
    C.P g m i x y = C.R g m i x y := by
  let a := x-y+1/2
  let b := y+1/2
  have ha : 2 < a.re := by unfold a; norm_num; linarith
  have hb : 3/2 < b.re := by unfold b; norm_num; linarith
  have ea : a-1/2 = x-y := add_sub_cancel_right _ _
  have eb : b-1/2 = y := add_sub_cancel_right _ _
  have hz : Z (x-y) = (x-y)^2 * zc a := by
    rw [← ea,Z_eq (show 1 < a.re by linarith),d,zc]
    ring
  obtain ⟨h₂,h₀,_,_⟩ := C.exchange_cells g ha hb
  have h₁ := C.exchange_middle g m ha hb
  rw [eb] at h₂ h₀
  rw [ea,eb] at h₁
  simp only [P,R,show (x+y)/2+3/4 = b+a/2 by unfold a b; ring,
    show x+1 = a+b by unfold a b; ring,hz]
  cases i
  · simp only [Bool.false_eq_true,ite_false]
    linear_combination q p (x+y)*Z (x+y)*W p x*(x-y)^2*gaussFactor p*h₁
  simp only [ite_true]
  linear_combination q p (x+y)*Z (x+y)*W p x*(x-y)^2*scale p m (x+y)*h₂ +
    q p (x+y)*Z (x+y)*W p x*(x-y)^2*scale p m (x+y)*p*coeff p m*h₀

end Coordinates

end RamifiedSiegelSeries.Spherical.QuadraticTwo

module

public import RamifiedSiegelSeries.GlobalLineContinuation
public import RamifiedSiegelSeries.GlobalFlagFactors

/-!
# Two overlapping tubes for the completed degree-two minimal Eisenstein series

Use x = a + b - 1 and y = b - 1/2. In these coordinates the two
simple reflections exchange x and y and negate y respectively.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex
variable (g : Sp 2 ℝ)

def planeChart (x y : ℂ) := (x-y)^2 *
  cleared g 1 ((x+y)/2+3/4) (x-y+1/2) * Z y * Z x * Z (x+y)

def lineChart (x y : ℂ) := y^2 *
  lineCleared g (x+1) (y+1/2) * Z (x-y) * Z x * Z (x+y)

theorem plane_symm (x y : ℂ) : planeChart g x y = planeChart g y x := by
  unfold planeChart
  rw [add_comm y x,show y-x+1/2 = 1-(x-y+1/2) by ring,cleared_reflection]
  ring

theorem line_symm (x y : ℂ) : lineChart g x (-y) = lineChart g x y := by
  unfold lineChart
  rw [show -y+1/2 = 1-(y+1/2) by ring,line_cleared_reflection,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem chart_overlap {x y : ℂ} (hx : 3/2 < x.re-y.re) (hy : 1 < y.re) :
    planeChart g x y = lineChart g x y := by
  let a := x-y+1/2
  let b := y+1/2
  have ha : 2 < a.re := by unfold a; norm_num; linarith
  have hb : 3/2 < b.re := by unfold b; norm_num; linarith
  have ha' : 1 < a.re := by linarith
  have hb' : 1 < b.re := by linarith
  have h₁ := Z_eq ha'
  have h₂ := Z_eq hb'
  rw [show a-1/2 = x-y by unfold a; ring] at h₁
  rw [show b-1/2 = y by unfold b; ring] at h₂
  have ea : (x-y)^2*(a*(1-a)) = d (x-y) := by unfold d a; ring
  have eb : y^2*(b*(1-b)) = d y := by unfold d b; ring
  unfold planeChart lineChart
  rw [show (x+y)/2+3/4 = b+a/2 by unfold a b; ring,
    show x+1 = a+b by unfold a b; ring,h₁,h₂,
    cleared_eq g 1 _ (ne_zero_of_one_lt_re ha') (show a ≠ 1 by intro h; simp [h] at ha'),
    line_cleared_eq g _ (ne_zero_of_one_lt_re hb') (show b ≠ 1 by intro h; simp [h] at hb'),
    ← mul_assoc _ (a*(1-a)),← mul_assoc _ (b*(1-b)),ea,eb]
  linear_combination -(d (x-y) * d y * Z x * Z (x+y)) * overlap g ha hb

def planeRegion (x y : ℂ) := 1 < x.re ∧ 1 < y.re ∧ 7/2 < x.re + y.re

def lineRegion (x y : ℂ) := 5/2 < x.re ∧ 3/2 < x.re-y.re ∧ 3/2 < x.re+y.re

theorem plane_tube {x y : ℂ} (h : planeRegion x y) : tube ((x+y)/2+3/4) (x-y+1/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨m,hm,hm'⟩ := exists_between
    (show max 2 (max (x.re-y.re+1/2) (y.re-x.re+1/2)) < x.re+y.re-3/2 by
      simp only [max_lt_iff]; exact ⟨by linarith,by linarith,by linarith⟩)
  simp only [max_lt_iff] at hm
  exact ⟨m,hm.1,by norm_num; linarith [hm.2.2],by norm_num; linarith [hm.2.1],
    by norm_num; linarith⟩

theorem line_tube {x y : ℂ} (h : lineRegion x y) : lineTube (x+1) (y+1/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨m,hm,hm'⟩ := exists_between
    (show max (3/2) (max (y.re+1/2) (-y.re+1/2)) < x.re-1 by
      simp only [max_lt_iff]; exact ⟨by linarith,by linarith,by linarith⟩)
  simp only [max_lt_iff] at hm
  exact ⟨m,hm.1,by norm_num; linarith [hm.2.2],by norm_num; linarith [hm.2.1],
    by norm_num; linarith⟩

theorem plane_diff {x y : ℂ → ℂ} (dx : Differentiable ℂ x) (dy : Differentiable ℂ y)
    {t : ℂ} (h : planeRegion (x t) (y t)) :
    DifferentiableAt ℂ (fun z => planeChart g (x z) (y z)) t := by
  have ds := ((dx.add dy).div_const 2).add_const (3/4)
  have da := (dx.sub dy).add_const (1/2)
  have hc := (cleared_holomorphic g 1 (by simp) ds da).differentiableAt
    ((tube_open ds da).mem_nhds (x := t) (plane_tube h))
  exact ((((((dx.sub dy).pow 2 t).mul hc).mul ((Z_diff.comp dy) t)).mul
    ((Z_diff.comp dx) t)).mul ((Z_diff.comp (dx.add dy)) t))

theorem line_diff {x y : ℂ → ℂ} (dx : Differentiable ℂ x) (dy : Differentiable ℂ y)
    {t : ℂ} (h : lineRegion (x t) (y t)) :
    DifferentiableAt ℂ (fun z => lineChart g (x z) (y z)) t := by
  have ds := dx.add_const 1
  have db := dy.add_const (1/2)
  have hc := (line_holomorphic g ds db).differentiableAt
    ((lineTube_open ds db).mem_nhds (x := t) (line_tube h))
  exact (((((dy.pow 2 t).mul hc).mul ((Z_diff.comp (dx.sub dy)) t)).mul
    ((Z_diff.comp dx) t)).mul ((Z_diff.comp (dx.add dy)) t))

end RamifiedSiegelSeries.Spherical.Flag

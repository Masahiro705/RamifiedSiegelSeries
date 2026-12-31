module

public import RamifiedSiegelSeries.GlobalLineIntegral

/-! # The second analytic continuation and the second reflection -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex
variable (g : Sp 2 ℝ)

def lineCompleted (s b : ℂ) :=
  lineRegular g s b - lineBase g s / b - lineBase g s / (1-b)

def lineCleared (s b : ℂ) := b * (1-b) * lineRegular g s b - lineBase g s

theorem line_cleared_eq (s : ℂ) {b : ℂ} (h₀ : b ≠ 0) (h₁ : b ≠ 1) :
    lineCleared g s b = b * (1-b) * lineCompleted g s b := by
  have h := sub_ne_zero.mpr (Ne.symm h₁)
  unfold lineCleared lineCompleted
  field_simp
  ring

theorem line_reflection (s b : ℂ) : lineCompleted g s (1-b) = lineCompleted g s b := by
  simp only [lineCompleted,lineRegular,sub_sub_cancel,linePart,Elliptic.regular_reflection]
  ring

theorem line_cleared_reflection (s b : ℂ) : lineCleared g s (1-b) = lineCleared g s b := by
  simp only [lineCleared,lineRegular,sub_sub_cancel,linePart,Elliptic.regular_reflection]
  ring

theorem siegel_root_reflection (a b : ℂ) :
    lineCompleted g ((a+2*b-1)+(1-b)) (1-b) = lineCompleted g (a+b) b := by
  rw [show ((a+2*b-1)+(1-b)) = a+b by ring,line_reflection]

theorem lineTube_open {s b : ℂ → ℂ} (ds : Differentiable ℂ s) (db : Differentiable ℂ b) :
    IsOpen {x | lineTube (s x) (b x)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨m,hm,hl,hr,hs⟩
  have ca := (continuous_re.comp db.continuous).continuousAt (x := x)
  have cs := (continuous_re.comp ds.continuous).continuousAt (x := x)
  filter_upwards [ca.eventually (lt_mem_nhds hl),ca.eventually (gt_mem_nhds hr),
    cs.eventually (lt_mem_nhds hs)] with y h₁ h₂ h₃
  exact ⟨m,hm,h₁,h₂,h₃⟩

theorem line_condition {s b : ℂ} (h : lineTube s b) : 2 < s.re := by
  obtain ⟨m,hm,_,_,hs⟩ := h
  linarith

variable {s b : ℂ → ℂ} (ds : Differentiable ℂ s) (db : Differentiable ℂ b)
include ds db in
theorem line_meromorphic :
    MeromorphicOn (fun y => lineCompleted g (s y) (b y)) {x | lineTube (s x) (b x)} := by
  let U := {x | lineTube (s x) (b x)}
  have hU := lineTube_open ds db
  have dr : DifferentiableOn ℂ (fun y => lineRegular g (s y) (b y)) U :=
    fun _ hy => (line_regular_diff g ds db hy).differentiableWithinAt
  have dl : DifferentiableOn ℂ (fun y => lineBase g (s y)) U :=
    fun y hy => ((line_base_diff g (line_condition hy)).comp y (ds y)).differentiableWithinAt
  intro x hx
  have hr := (dr.analyticAt (hU.mem_nhds hx)).meromorphicAt
  have hl := (dl.analyticAt (hU.mem_nhds hx)).meromorphicAt
  have hb := (db.analyticAt x).meromorphicAt
  exact (hr.sub (hl.div hb)).sub (hl.div ((MeromorphicAt.const 1 x).sub hb))

include ds db in
theorem line_holomorphic :
    DifferentiableOn ℂ (fun y => lineCleared g (s y) (b y)) {x | lineTube (s x) (b x)} := by
  intro x hx
  exact ((((db.mul ((differentiable_const _).sub db) x).mul
    (line_regular_diff g ds db hx)).sub
      ((line_base_diff g (line_condition hx)).comp x (ds x))).differentiableWithinAt)

theorem lineCompleted_sum {a b : ℂ} (ha : 2 < a.re) (hb : 3/2 < b.re) :
    (∑' l, lineTerm g (a+b) b l) = 2 * lineCompleted g (a+b) b := by
  have hs := line_total g ha hb
  have hn := line_summable_cpow g (s := a+b) (by rw [add_re]; linarith)
  simp only [lineCompleted,lineRegular,lineBase,line_part_eq]
  rw [(hs.add (hn.div_const _)).tsum_add (hn.div_const _),hs.tsum_add (hn.div_const _),
    tsum_div_const,tsum_div_const]
  ring

/-- On the initial chamber both regularizations continue the same series
with the archimedean and finite Euler factors of both simple roots. -/
theorem overlap {a b : ℂ} (ha : 2 < a.re) (hb : 3/2 < b.re) :
    zetaFactor a * lineCompleted g (a+b) b = zetaFactor b * completed g 1 (b+a/2) a := by
  have h := (line_sum g ha hb).tsum_eq
  rw [tsum_mul_left,lineCompleted_sum g ha hb] at h
  linear_combination h / 2

end RamifiedSiegelSeries.Spherical.Flag

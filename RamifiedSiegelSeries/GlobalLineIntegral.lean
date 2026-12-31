module

public import RamifiedSiegelSeries.GlobalLineSeries

/-! # Normal convergence in the complementary tube by exchanging the two sums -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex
variable (g : Sp 2 ℝ)

def linePart (s b : ℂ) (l : Line) :=
  (L g l:ℂ)^(-s) * (Elliptic.thetaPair (lineShape g (frame l))).Λ₀ b

def lineRegular (s b : ℂ) := (∑' l, linePart g s b l) / 2
def lineBase (s : ℂ) := (∑' l, (L g l:ℂ)^(-s)) / 2

def lineTube (s b : ℂ) := ∃ m : ℝ, 3/2 < m ∧ 1-m < b.re ∧ b.re < m ∧ 2+m < s.re

theorem lineTube_reflect (s b : ℂ) : lineTube s (1-b) ↔ lineTube s b := by
  simp only [lineTube,sub_re,one_re]
  constructor <;> rintro ⟨m,hm,h,h',hs⟩ <;> exact ⟨m,hm,by linarith,by linarith,hs⟩

theorem line_part_eq (s b : ℂ) (l : Line) : linePart g s b l = lineTerm g s b l +
    (L g l:ℂ)^(-s)/b + (L g l:ℂ)^(-s)/(1-b) := by
  rw [lineTerm,Elliptic.completed_eq,linePart]
  ring

theorem line_initial {s b : ℂ} (hb : 3/2 < b.re) (hs : 2+b.re < s.re) :
    Summable (linePart g s b) := by
  have ht := line_total g (a := s-b) (by rw [sub_re]; linarith) hb
  rw [sub_add_cancel] at ht
  have hl := line_summable_cpow g (show 2 < s.re by linarith)
  exact ((ht.add (hl.div_const b)).add (hl.div_const (1-b))).congr
    (fun l => (line_part_eq g s b l).symm)

theorem line_bound {m r : ℝ} (hm : 3/2 < m) (hr : 2+m < r) :
    Summable (fun l => L g l ^ (-r) *
      (2 * ‖(Elliptic.thetaPair (lineShape g (frame l))).Λ₀ m‖)) := by
  have hi := (line_initial g (s := r) (b := m) hm hr).norm.mul_left 2
  refine hi.congr fun l => ?_
  rw [linePart,norm_mul,norm_cpow_eq_rpow_re_of_pos (L_pos g l),neg_re,ofReal_re,mul_left_comm]

theorem line_part_bound {s b : ℂ} {m : ℝ} (hl : 1-m ≤ b.re) (hr : b.re ≤ m)
    (l : Line) :
    ‖linePart g s b l‖ ≤ L g l ^ (-s.re) *
      (2 * ‖(Elliptic.thetaPair (lineShape g (frame l))).Λ₀ m‖) := by
  rw [linePart,norm_mul,norm_cpow_eq_rpow_re_of_pos (L_pos g l),neg_re]
  exact mul_le_mul_of_nonneg_left ((Elliptic.regular_strip _ hl hr).trans
    (mul_le_mul_of_nonneg_left (re_le_norm _) (by norm_num)))
    (Real.rpow_nonneg (L_pos g l).le _)

theorem line_summable_part {s b : ℂ} (h : lineTube s b) :
    Summable (linePart g s b) := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  exact Summable.of_norm_bounded (line_bound g hm hs) (line_part_bound g hl.le hr.le)

private theorem two_ends {s l r x : ℝ} (hx : 0 < x) (hl : l < s) (hr : s < r) :
    x ^ (-s) ≤ x ^ (-l) + x ^ (-r) := by
  rcases le_total 1 x with h|h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hl.le))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge hx h (neg_le_neg hr.le))

theorem line_base_diff {s : ℂ} (hs : 2 < s.re) : DifferentiableAt ℂ (lineBase g) s := by
  obtain ⟨l,hl,h₁⟩ := exists_between hs
  obtain ⟨r,h₂⟩ := exists_gt s.re
  let U := {z : ℂ | l < z.re ∧ z.re < r}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hu := (line_summable g hl).add (line_summable g (hs.trans h₂))
  have h : DifferentiableOn ℂ (fun z => ∑' u, (L g u:ℂ)^(-z)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun u z => (L g u:ℂ)^(-z)) hu ?_ hU ?_
    · exact fun u => differentiableOn_id.neg.const_cpow
        (.inl (ofReal_ne_zero.mpr (L_pos g u).ne'))
    · intro u z hz
      rw [norm_cpow_eq_rpow_re_of_pos (L_pos g u),neg_re]
      exact two_ends (L_pos g u) hz.1 hz.2
  exact (h.differentiableAt (hU.mem_nhds ⟨h₁,h₂⟩)).div_const _

theorem line_regular_diff {s b : ℂ → ℂ} (ds : Differentiable ℂ s)
    (db : Differentiable ℂ b) {x : ℂ} (h : lineTube (s x) (b x)) :
    DifferentiableAt ℂ (fun y => lineRegular g (s y) (b y)) x := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  obtain ⟨l,hl',hx⟩ := exists_between hs
  obtain ⟨r,hx'⟩ := exists_gt (s x).re
  let U := {y | (1-m < (b y).re ∧ (b y).re < m) ∧ (l < (s y).re ∧ (s y).re < r)}
  have ca := continuous_re.comp db.continuous
  have cs := continuous_re.comp ds.continuous
  have hU : IsOpen U := ((isOpen_lt continuous_const ca).inter
    (isOpen_lt ca continuous_const)).inter
    ((isOpen_lt continuous_const cs).inter (isOpen_lt cs continuous_const))
  have hu := (line_bound g hm hl').add (line_bound g hm (hs.trans hx'))
  have D : DifferentiableOn ℂ (fun y => ∑' v, linePart g (s y) (b y) v) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun v y => linePart g (s y) (b y) v) hu ?_ hU ?_
    · intro v
      have hv := ofReal_ne_zero.mpr (L_pos g v).ne'
      exact ((ds.neg.const_cpow (.inl hv)).mul
        ((Elliptic.completed_entire _).comp db)).differentiableOn
    · intro v y hy
      refine (line_part_bound g hy.1.1.le hy.1.2.le v).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (two_ends (L_pos g v) hy.2.1 hy.2.2) (by positivity)
  exact (D.differentiableAt (hU.mem_nhds ⟨⟨hl,hr⟩,hx,hx'⟩)).div_const _

end RamifiedSiegelSeries.Spherical.Flag

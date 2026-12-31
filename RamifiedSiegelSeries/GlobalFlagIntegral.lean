module

public import RamifiedSiegelSeries.GlobalFlagBound

/-! # Normal convergence across the Levi wall -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Filter Topology
variable (g : Sp 2 ℝ) (w : Plane → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)

def baseTerm (s : ℂ) (v : Plane) := w v * (vol g v : ℂ)^(-s)

def base (s : ℂ) := (∑' v, baseTerm g w s v) / 2

theorem base_eq (s : ℂ) :
    base g w s = (Nat.factorial 2:ℂ)^s / 2 * weighted w (metric g) s := by
  rw [base,weighted,div_mul_eq_mul_div,← tsum_mul_left]
  congr 1
  refine tsum_congr fun v => ?_
  have h := metric_term g (liftFrame v) s
  rw [liftFrame_spec] at h
  rw [mul_left_comm,h]
  rfl

include hw in
theorem base_diff : DifferentiableOn ℂ (base g w) (domain₂) := by
  simp_rw [show base g w = _ from funext (base_eq g w)]
  have hf : (Nat.factorial 2:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 2
  exact ((differentiable_id.const_cpow (.inl hf)).div_const _).differentiableOn.mul
    (degree_two_diff (metric_pos g) w hw)

def part (s a : ℂ) (v : Plane) :=
  baseTerm g w s v * (Elliptic.thetaPair (shape g (liftFrame v))).Λ₀ a

def regular (s a : ℂ) := (∑' v, part g w s a v) / 2

def tube (s a : ℂ) := ∃ m : ℝ, 2 < m ∧ 1-m < a.re ∧ a.re < m ∧ 3/2+m/2 < s.re

theorem tube_reflect (s a : ℂ) : tube s (1-a) ↔ tube s a := by
  simp only [tube,sub_re,one_re]
  constructor <;> rintro ⟨m,hm,h,h',hs⟩ <;> exact ⟨m,hm,by linarith,by linarith,hs⟩

theorem tube_domain {s a : ℂ} (h : tube s a) : s ∈ domain₂ := by
  obtain ⟨m,hm,_,_,hs⟩ := h
  change 3/2 < s.re
  linarith

theorem regular_reflection (s a : ℂ) : regular g w s (1-a) = regular g w s a := by
  simp only [regular,part,Elliptic.regular_reflection]

include hw

theorem baseTerm_le (s : ℂ) (v : Plane) :
    ‖baseTerm g w s v‖ ≤ vol g v ^ (-s.re) := by
  rw [baseTerm,norm_mul,norm_cpow_eq_rpow_re_of_pos (vol_pos g v),neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (vol_pos g v).le _) (hw v)

theorem summable_base {s : ℂ} (hs : s ∈ domain₂) : Summable (baseTerm g w s) := by
  change 3/2 < s.re at hs
  exact Summable.of_norm_bounded (vol_summable g hs) (baseTerm_le g w hw s)

theorem part_bound {s a : ℂ} {m : ℝ}
    (hm : 2 < m) (hl : 1-m ≤ a.re) (hr : a.re ≤ m) (v : Plane) :
    ‖part g w s a v‖ ≤ majorant g m s.re v := by
  rw [part,norm_mul]
  exact mul_le_mul (baseTerm_le g w hw s v) (shape_strip g _ hm hl hr)
    (norm_nonneg _) (Real.rpow_nonneg (vol_pos g v).le _)

theorem summable_part {s a : ℂ} (h : tube s a) : Summable (part g w s a) := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  exact Summable.of_norm_bounded (majorant_summable g hm hs) (part_bound g w hw hm hl.le hr.le)

theorem part_strip {s a : ℂ} {m l r : ℝ}
    (hm : 2 < m) (hl : 1-m ≤ a.re) (hr : a.re ≤ m) (h₁ : l ≤ s.re) (h₂ : s.re ≤ r)
    (v : Plane) : ‖part g w s a v‖ ≤ majorant g m l v + majorant g m r v := by
  refine (part_bound g w hw hm hl hr v).trans ?_
  have hv := vol_pos g v
  have hh := mass_nonneg g m
  unfold majorant polarBound
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total 1 (vol g v) with h|h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg h₁))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge hv h (neg_le_neg h₂))

/-- Holomorphy along every entire curve inside the domain of normal convergence.
In particular we may hold either the plane exponent or the unnormalised
flag exponent fixed. -/
theorem regular_diff {s a : ℂ → ℂ} (ds : Differentiable ℂ s) (da : Differentiable ℂ a)
    {x : ℂ} (h : tube (s x) (a x)) :
    DifferentiableAt ℂ (fun y => regular g w (s y) (a y)) x := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  obtain ⟨l,hl',hx⟩ := exists_between hs
  obtain ⟨r,hx'⟩ := exists_gt (s x).re
  let U := {y | (1-m < (a y).re ∧ (a y).re < m) ∧ (l < (s y).re ∧ (s y).re < r)}
  have ca := continuous_re.comp da.continuous
  have cs := continuous_re.comp ds.continuous
  have hU : IsOpen U := ((isOpen_lt continuous_const ca).inter
    (isOpen_lt ca continuous_const)).inter
    ((isOpen_lt continuous_const cs).inter (isOpen_lt cs continuous_const))
  have hu := (majorant_summable g hm hl').add (majorant_summable g hm
    (hl'.trans (hx.trans hx')))
  have D : DifferentiableOn ℂ (fun y => ∑' v, part g w (s y) (a y) v) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun v y => part g w (s y) (a y) v) hu ?_ hU ?_
    · intro v
      have hv := ofReal_ne_zero.mpr (vol_pos g v).ne'
      exact (((differentiable_const (w v)).mul (ds.neg.const_cpow (.inl hv))).mul
        ((Elliptic.completed_entire _).comp da)).differentiableOn
    · exact fun v y hy => part_strip g w hw hm hy.1.1.le hy.1.2.le hy.2.1.le hy.2.2.le v
  exact (D.differentiableAt (hU.mem_nhds ⟨⟨hl,hr⟩,hx,hx'⟩)).div_const _

end RamifiedSiegelSeries.Spherical.Flag

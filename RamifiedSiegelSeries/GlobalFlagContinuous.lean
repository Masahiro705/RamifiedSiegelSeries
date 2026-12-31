module

public import RamifiedSiegelSeries.GlobalLineContinuation

/-!
# Joint continuity of the regularized plane and line series

On a product of two strips the same summable majorant controls all
terms. This also gives continuity at the parameters where a polar
factor has been cleared.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex

private def box (m l r : ℝ) :=
  {p : ℂ × ℂ | (1-m < p.2.re ∧ p.2.re < m) ∧ l < p.1.re ∧ p.1.re < r}

private theorem box_open (m l r : ℝ) : IsOpen (box m l r) := by
  have ca := continuous_re.comp (continuous_snd (X := ℂ))
  have cs := continuous_re.comp (continuous_fst (Y := ℂ))
  exact ((isOpen_lt continuous_const ca).inter (isOpen_lt ca continuous_const)).inter
    ((isOpen_lt continuous_const cs).inter (isOpen_lt cs continuous_const))

variable (g : Sp 2 ℝ)

theorem regular_continuous (w : Plane → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    {s a : ℂ} (h : tube s a) :
    ContinuousAt (fun p : ℂ × ℂ => regular g w p.1 p.2) (s,a) := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  obtain ⟨l,hl',hx⟩ := exists_between hs
  obtain ⟨r,hx'⟩ := exists_gt s.re
  have hu := (majorant_summable g hm hl').add (majorant_summable g hm (hs.trans hx'))
  have D : ContinuousOn (fun p : ℂ × ℂ => ∑' v, part g w p.1 p.2 v) (box m l r) := by
    refine continuousOn_tsum (f := fun v (p : ℂ × ℂ) => part g w p.1 p.2 v) ?_ hu ?_
    · intro v
      have hv := ofReal_ne_zero.mpr (vol_pos g v).ne'
      exact ((continuous_const.mul (continuous_fst.neg.const_cpow (.inl hv))).mul
        ((Elliptic.completed_entire _).continuous.comp continuous_snd)).continuousOn
    · exact fun v p hp => part_strip g w hw hm hp.1.1.le hp.1.2.le hp.2.1.le hp.2.2.le v
  exact (D.continuousAt ((box_open m l r).mem_nhds ⟨⟨hl,hr⟩,hx,hx'⟩)).div_const _

theorem cleared_continuous (w : Plane → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    {s a : ℂ} (h : tube s a) :
    ContinuousAt (fun p : ℂ × ℂ => cleared g w p.1 p.2) (s,a) := by
  have ho : IsOpen domain₂ := isOpen_lt continuous_const continuous_re
  have hb := (base_diff g w hw).continuousOn.continuousAt (ho.mem_nhds (tube_domain h))
  exact ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)).mul
    (regular_continuous g w hw h)).sub (hb.comp (x := (s,a)) (f := Prod.fst) continuousAt_fst)

theorem plane_continuous {s a : ℂ} (h : tube s a) :
    ContinuousAt (fun p : ℂ × ℂ => cleared g 1 p.1 p.2) (s,a) :=
  cleared_continuous g 1 (by simp) h

private theorem bound_between {s l r x : ℝ} (hx : 0 < x) (hl : l < s) (hr : s < r) :
    x ^ (-s) ≤ x ^ (-l) + x ^ (-r) := by
  rcases le_total 1 x with h|h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hl.le))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge hx h (neg_le_neg hr.le))

theorem line_regular_continuous {s b : ℂ} (h : lineTube s b) :
    ContinuousAt (fun p : ℂ × ℂ => lineRegular g p.1 p.2) (s,b) := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  obtain ⟨l,hl',hx⟩ := exists_between hs
  obtain ⟨r,hx'⟩ := exists_gt s.re
  have hu := (line_bound g hm hl').add (line_bound g hm (hs.trans hx'))
  have D : ContinuousOn (fun p : ℂ × ℂ => ∑' v, linePart g p.1 p.2 v) (box m l r) := by
    refine continuousOn_tsum (f := fun v (p : ℂ × ℂ) => linePart g p.1 p.2 v) ?_ hu ?_
    · intro v
      have hv := ofReal_ne_zero.mpr (L_pos g v).ne'
      exact ((continuous_fst.neg.const_cpow (.inl hv)).mul
        ((Elliptic.completed_entire _).continuous.comp continuous_snd)).continuousOn
    · intro v p hp
      refine (line_part_bound g hp.1.1.le hp.1.2.le v).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (bound_between (L_pos g v) hp.2.1 hp.2.2) (by positivity)
  exact (D.continuousAt ((box_open m l r).mem_nhds ⟨⟨hl,hr⟩,hx,hx'⟩)).div_const _

theorem line_continuous {s b : ℂ} (h : lineTube s b) :
    ContinuousAt (fun p : ℂ × ℂ => lineCleared g p.1 p.2) (s,b) := by
  have hb := (line_base_diff g (line_condition h)).continuousAt
  exact ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)).mul
    (line_regular_continuous g h)).sub (hb.comp (x := (s,b)) (f := Prod.fst) continuousAt_fst)

end RamifiedSiegelSeries.Spherical.Flag

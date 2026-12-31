module

public import RamifiedSiegelSeries.GlobalFlagExterior
public import RamifiedSiegelSeries.GlobalFlagContinuous

/-! # Analyticity across the joins of the eight Weyl chambers -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Filter Topology
variable (g : Sp 2 ℝ) {x y : ℂ}

theorem good_plane (h : planeRegion x y) : Good (planeChart g) x y := by
  constructor
  · let r := fun p : ℂ × ℂ => ((p.1+p.2)/2+3/4,p.1-p.2+1/2)
    have hr : Continuous r := by unfold r; fun_prop
    have hc : ContinuousAt (fun p => cleared g 1 (r p).1 (r p).2) (x,y) :=
      (plane_continuous g (plane_tube h)).tendsto.comp (hr.continuousAt (x := (x,y))).tendsto
    have hz := Z_diff.continuous
    exact (((((continuous_fst.sub continuous_snd).pow 2).continuousAt.mul hc).mul
      ((hz.comp continuous_snd).continuousAt)).mul ((hz.comp continuous_fst).continuousAt)).mul
      (hz.comp (continuous_fst.add continuous_snd)).continuousAt
  · rintro u v hu hv t rfl rfl
    exact plane_diff g hu hv h

theorem good_line (h : lineRegion x y) : Good (lineChart g) x y := by
  constructor
  · let r := fun p : ℂ × ℂ => (p.1+1,p.2+1/2)
    have hr : Continuous r := by unfold r; fun_prop
    have hc : ContinuousAt (fun p => lineCleared g (r p).1 (r p).2) (x,y) :=
      (line_continuous g (line_tube h)).tendsto.comp (hr.continuousAt (x := (x,y))).tendsto
    have hz := Z_diff.continuous
    exact ((((continuous_snd.pow 2).continuousAt.mul hc).mul
      ((hz.comp (continuous_fst.sub continuous_snd)).continuousAt)).mul
      ((hz.comp continuous_fst).continuousAt)).mul
      (hz.comp (continuous_fst.add continuous_snd)).continuousAt
  · rintro u v hu hv t rfl rfl
    exact line_diff g hu hv h

theorem good_positive (hx : 10 < x.re) (hy : 1 < y.re) : Good (exterior g) x y := by
  have hx' : 1 < x.re := by linarith
  refine (good_plane g ⟨hx',hy,by linarith⟩).congr ?_
  have h₁ : ContinuousAt (fun p : ℂ × ℂ => p.1.re) (x,y) := by fun_prop
  have h₂ : ContinuousAt (fun p : ℂ × ℂ => p.2.re) (x,y) := by fun_prop
  filter_upwards [h₁.eventually (lt_mem_nhds hx'),h₂.eventually (lt_mem_nhds hy)] with p hp hq
  exact (exterior_plane g hp hq).symm

theorem good_axis (hx : 10 < x.re) (hy : |y.re| < 3) : Good (exterior g) x y := by
  have hx' : 5 < x.re := by linarith
  obtain ⟨hm,hp⟩ := abs_lt.mp hy
  refine (good_line g (x := x) (y := y) ⟨by linarith,by linarith,by linarith⟩).congr ?_
  have h₁ : ContinuousAt (fun p : ℂ × ℂ => p.1.re) (x,y) := by fun_prop
  have h₂ : ContinuousAt (fun p : ℂ × ℂ => |p.2.re|) (x,y) := by fun_prop
  filter_upwards [h₁.eventually (lt_mem_nhds hx'),h₂.eventually (gt_mem_nhds hy)] with p hp hq
  exact (exterior_line g hp hq).symm

theorem good_right (hx : 10 < x.re) : Good (exterior g) x y := by
  by_cases h : |y.re| < 3
  · exact good_axis g hx h
  rcases lt_abs.mp (show 1 < |y.re| by linarith) with h|h
  · exact good_positive g hx h
  apply good_swap
  apply good_neg
  apply good_swap
  exact good_positive g hx (by rwa [neg_re])

theorem good_vertical (hx : 10 < |x.re|) : Good (exterior g) x y := by
  rcases lt_abs.mp hx with h|h
  · exact good_right g h
  exact good_neg g (good_right g (by rwa [neg_re]))

theorem exterior_good (x y : ℂ) (h : 10 < |x.re| ∨ 10 < |y.re|) :
    Good (exterior g) x y := by
  rcases h with h|h
  · exact good_vertical g h
  exact good_swap g (good_vertical g h)

end RamifiedSiegelSeries.Spherical.Flag

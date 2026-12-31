module

public import RamifiedSiegelSeries.GlobalFlagGluing

/-! # Propagation of the two Weyl equations from a single open seed -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Filter Set Topology
variable {g : Sp 2 ℝ}

theorem entire_unique {f h : ℂ → ℂ} (df : Differentiable ℂ f) (dh : Differentiable ℂ h)
    {z : ℂ} (he : f =ᶠ[𝓝 z] h) : f = h :=
  (df.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (dh.differentiableOn.analyticOnNhd isOpen_univ) he

theorem right_unique {f h : ℂ → ℂ} {r : ℝ}
    (df : ∀ z : ℂ, r < z.re → DifferentiableAt ℂ f z)
    (dh : ∀ z : ℂ, r < z.re → DifferentiableAt ℂ h z)
    (he : ∀ z : ℂ, r < z.re → 11 < z.re → f z = h z) :
    ∀ z : ℂ, r < z.re → f z = h z := by
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : DifferentiableOn ℂ f U := fun z hz => (df z hz).differentiableWithinAt
  have hh : DifferentiableOn ℂ h U := fun z hz => (dh z hz).differentiableWithinAt
  let z : ℂ := (max r 11 + 1 : ℝ)
  have hr : r < z.re := by dsimp [z]; linarith [le_max_left r (11:ℝ)]
  have ht : 11 < z.re := by dsimp [z]; linarith [le_max_right r (11:ℝ)]
  have H := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hh.analyticOnNhd hU)
    (convex_halfSpace_re_gt r).isPreconnected (z₀ := z) hr (by
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hr),
        continuous_re.continuousAt.eventually (lt_mem_nhds ht)] with t h₁ h₂
      exact he t h₁ h₂)
  exact fun _ hz => H hz

structure Extension (g : Sp 2 ℝ) where
  F : ℂ → ℂ → ℂ
  diff : ∀ u v : ℂ → ℂ, Differentiable ℂ u → Differentiable ℂ v →
    Differentiable ℂ (fun t => F (u t) (v t))
  seed : ∀ x y : ℂ, y.re < -20 → F x y = exterior g x y

namespace Extension
variable (E : Extension g)

theorem vertical {x : ℂ} (hx : 10 < |x.re|) (y : ℂ) :
    E.F x y = exterior g x y := by
  have d : Differentiable ℂ (exterior g x) := fun z =>
    (good_vertical g (y := z) hx).2 _ _ (differentiable_const x) differentiable_id z rfl rfl
  have h := entire_unique (f := E.F x) (E.diff _ _ (differentiable_const x) differentiable_id) d
    (z := -21) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (gt_mem_nhds (show (-21:ℂ).re < -20 by norm_num))] with t ht
      exact E.seed x t ht)
  exact congrFun h y

theorem horizontal (x : ℂ) {y : ℂ} (hy : 10 < |y.re|) :
    E.F x y = exterior g x y := by
  have d : Differentiable ℂ (fun z => exterior g z y) := fun z =>
    (exterior_good g z y (.inr hy)).2 _ _ differentiable_id (differentiable_const y) z rfl rfl
  have h := entire_unique (E.diff _ _ differentiable_id (differentiable_const y)) d
    (z := 11) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 10 < (11:ℂ).re by norm_num))] with t ht
      exact E.vertical (ht.trans_le (le_abs_self _)) y)
  exact congrFun h x

theorem swap (x y : ℂ) : E.F x y = E.F y x := by
  have h := entire_unique (E.diff _ _ differentiable_id (differentiable_const y))
    (E.diff _ _ (differentiable_const y) differentiable_id) (z := 11) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 10 < (11:ℂ).re by norm_num))] with t ht
      have ht' := ht.trans_le (le_abs_self _)
      exact (E.vertical ht' y).trans ((exterior_swap g t y).trans (E.horizontal y ht').symm))
  exact congrFun h x

theorem neg (x y : ℂ) : E.F (-x) y = E.F x y := by
  have h := entire_unique (E.diff _ _ (differentiable_const (-x)) differentiable_id)
    (E.diff _ _ (differentiable_const x) differentiable_id) (z := 11) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 10 < (11:ℂ).re by norm_num))] with t ht
      have ht' := ht.trans_le (le_abs_self _)
      exact (E.horizontal _ ht').trans ((exterior_neg g x t).trans (E.horizontal _ ht').symm))
  exact congrFun h y

theorem plane {x y : ℂ} (h : planeRegion x y) :
    E.F x y = planeChart g x y := by
  obtain ⟨hx,hy,hxy⟩ := h
  have H (z : ℂ) (hz : max 1 (7/2-y.re) < z.re) : planeRegion z y :=
    ⟨(max_lt_iff.mp hz).1,hy,by linarith [(max_lt_iff.mp hz).2]⟩
  refine right_unique (f := fun t => E.F t y) (h := fun t => planeChart g t y)
    (fun _ _ => E.diff _ _ differentiable_id (differentiable_const y) _)
    (fun t ht => plane_diff g differentiable_id (differentiable_const y) (H t ht)) ?_ x
      (max_lt_iff.mpr ⟨hx,by linarith⟩)
  intro z hz hz'
  rw [E.vertical (by linarith [le_abs_self z.re] : 10 < |z.re|)]
  exact exterior_plane g (H z hz).1 hy

theorem line {x y : ℂ} (h : lineRegion x y) :
    E.F x y = lineChart g x y := by
  obtain ⟨hx,hy,hxy⟩ := h
  let c := max (5/2) (max (3/2+y.re) (3/2-y.re))
  have H (z : ℂ) (hz : c < z.re) : lineRegion z y := by
    simp only [c,max_lt_iff] at hz
    exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  refine right_unique (f := fun t => E.F t y) (h := fun t => lineChart g t y)
    (fun _ _ => E.diff _ _ differentiable_id (differentiable_const y) _)
    (fun t ht => line_diff g differentiable_id (differentiable_const y) (H t ht)) ?_ x
      (max_lt_iff.mpr ⟨hx,max_lt_iff.mpr ⟨by linarith,by linarith⟩⟩)
  intro z hz hz'
  rcases lt_or_ge 1 |y.re| with he|he
  · rcases lt_abs.mp he with h'|h'
    · rw [← chart_overlap g (H z hz).2.1 h']
      exact E.plane ⟨by linarith,h',by linarith⟩
    · rw [← line_symm,← E.swap,← E.neg,E.swap]
      rw [← chart_overlap g (by rw [neg_re]; linarith [(H z hz).2.2]) (by rwa [neg_re])]
      exact E.plane ⟨by linarith,by rwa [neg_re],by rw [neg_re]; linarith⟩
  rw [E.vertical (by linarith [le_abs_self z.re] : 10 < |z.re|)]
  exact exterior_line g (by linarith) (by linarith)

end Extension
end RamifiedSiegelSeries.Spherical.Flag

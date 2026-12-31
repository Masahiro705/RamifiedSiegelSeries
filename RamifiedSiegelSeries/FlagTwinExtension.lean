module

public import RamifiedSiegelSeries.FlagTwin

/-! # Hartogs continuation with the two long-root components -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag.Twin
open Complex Filter Topology
variable (T : Twin) (i : Bool)

def F := Hartogs.extend (T.outside i)

theorem diff (u v : ℂ → ℂ) (du : Differentiable ℂ u) (dv : Differentiable ℂ v) :
    Differentiable ℂ (fun z => T.F i (u z) (v z)) :=
  Hartogs.extend_diff (T.outside_good i) du dv

theorem seed (x y : ℂ) (hy : y.re < -20) : T.F i x y = T.outside i x y :=
  Hartogs.extend_eq (T.outside_good i) hy

theorem vertical {x : ℂ} (hx : 10 < |x.re|) (y : ℂ) :
    T.F i x y = T.outside i x y := by
  have d : Differentiable ℂ (T.outside i x) := fun z =>
    (T.good_vertical i (y := z) hx).2 _ _ (differentiable_const x) differentiable_id z rfl rfl
  have h := entire_unique (f := T.F i x) (T.diff i _ _ (differentiable_const x) differentiable_id) d
    (z := -21) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (gt_mem_nhds (show (-21:ℂ).re < -20 by norm_num))] with t ht
      exact T.seed i x t ht)
  exact congrFun h y

theorem horizontal (x : ℂ) {y : ℂ} (hy : 10 < |y.re|) :
    T.F i x y = T.outside i x y := by
  have d : Differentiable ℂ (fun z => T.outside i z y) := fun z =>
    (T.outside_good i z y (.inr hy)).2 _ _ differentiable_id (differentiable_const y) z rfl rfl
  have h := entire_unique (T.diff i _ _ differentiable_id (differentiable_const y)) d
    (z := 11) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 10 < (11:ℂ).re by norm_num))] with t ht
      exact T.vertical i (ht.trans_le (le_abs_self _)) y)
  exact congrFun h x

theorem F_swap (x y : ℂ) : T.F i x y = T.F i y x := by
  have h := entire_unique (T.diff i _ _ differentiable_id (differentiable_const y))
    (T.diff i _ _ (differentiable_const y) differentiable_id) (z := 11) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 10 < (11:ℂ).re by norm_num))] with t ht
      have ht' := ht.trans_le (le_abs_self _)
      exact (T.vertical i ht' y).trans ((T.outside_swap i t y).trans (T.horizontal i y ht').symm))
  exact congrFun h x

theorem F_neg (x y : ℂ) : T.F i (-x) y = T.F (!i) x y := by
  have h := entire_unique (T.diff i _ _ (differentiable_const (-x)) differentiable_id)
    (T.diff (!i) _ _ (differentiable_const x) differentiable_id) (z := 11) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 10 < (11:ℂ).re by norm_num))] with t ht
      have ht' := ht.trans_le (le_abs_self _)
      exact (T.horizontal i _ ht').trans ((T.outside_neg i x t).trans (T.horizontal (!i) _ ht').symm))
  exact congrFun h y

theorem F_plane {x y : ℂ} (h : planeRegion x y) :
    T.F i x y = T.P i x y := by
  obtain ⟨hx,hy,hxy⟩ := h
  have H (z : ℂ) (hz : max 1 (7/2-y.re) < z.re) : planeRegion z y :=
    ⟨(max_lt_iff.mp hz).1,hy,by linarith [(max_lt_iff.mp hz).2]⟩
  refine right_unique (f := fun t => T.F i t y) (h := fun t => T.P i t y)
    (fun _ _ => T.diff i _ _ differentiable_id (differentiable_const y) _)
    (fun t ht => (T.plane i (H t ht)).2 _ _ differentiable_id (differentiable_const y) t rfl rfl) ?_ x
      (max_lt_iff.mpr ⟨hx,by linarith⟩)
  intro z hz hz'
  rw [T.vertical i (by linarith [le_abs_self z.re] : 10 < |z.re|)]
  exact T.outside_plane i (H z hz).1 hy

theorem reflect (x y : ℂ) : T.F i (-y) (-x) = T.F i x y := by
  rw [T.F_neg,T.F_swap,T.F_neg,Bool.not_not]

end RamifiedSiegelSeries.Spherical.Flag.Twin

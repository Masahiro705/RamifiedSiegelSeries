module

public import RamifiedSiegelSeries.GlobalHartogsDisk
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Holomorphic extension from an exterior tube

At fixed first coordinate, any two admissible radii give holomorphic
functions on a common left half-plane. They agree far to the left by
the mean value property, hence on that half-plane. This allows the
radius to be held fixed locally along any entire curve.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hartogs
open Complex Filter Topology

variable {F : ℂ → ℂ → ℂ} (h : ExteriorRegular F)

theorem exists_window (x y : ℂ) : ∃ R, window R x y := by
  obtain ⟨R,hR⟩ := exists_gt (max (4*(|x.re|+10)^2) (y.re + 11))
  exact ⟨R,max_lt_iff.mp hR⟩

include h in
theorem diskMean_agree {x y : ℂ} {R S : ℝ} (hR : window R x y) (hS : window S x y) :
    diskMean F R x y = diskMean F S x y := by
  let U := {z : ℂ | z.re < min R S - 11}
  have ho : IsOpen U := isOpen_lt continuous_re continuous_const
  have hp : IsPreconnected U :=
    (convex_halfSpace_lt reLm.isLinear (min R S - 11)).isPreconnected
  have hd (r : ℝ) (hr : window r x y) (hm : min R S ≤ r) :
      AnalyticOnNhd ℂ (diskMean F r x) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    change z.re < min R S - 11 at hz
    have hw : window r x z := ⟨hr.1,by linarith⟩
    exact (diskMean_diff h (differentiable_const x) differentiable_id hw).differentiableWithinAt
  have h₀ : (-21:ℂ) ∈ U := by
    change (-21:ℂ).re < min R S - 11
    have hm := lt_min (window_pos hR.1) (window_pos hS.1)
    norm_num
    linarith
  have he : diskMean F R x =ᶠ[𝓝 (-21:ℂ)] diskMean F S x := by
    have ht : ∀ᶠ z in 𝓝 (-21:ℂ), z.re < -20 :=
      continuous_re.continuousAt.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [ht] with z hz
    rw [diskMean_eq h hR.1 hz,diskMean_eq h hS.1 hz]
  exact (hd R hR (min_le_left _ _)).eqOn_of_preconnected_of_eventuallyEq
    (hd S hS (min_le_right _ _)) hp h₀ he
    (show y ∈ U from lt_sub_iff_add_lt.mpr (lt_min hR.2 hS.2))

def extend (F : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  diskMean F (exists_window x y).choose x y

include h in
theorem extend_diff {u v : ℂ → ℂ} (du : Differentiable ℂ u) (dv : Differentiable ℂ v) :
    Differentiable ℂ (fun t => extend F (u t) (v t)) := by
  intro t
  obtain ⟨R,hR⟩ := exists_window (u t) (v t)
  apply (diskMean_diff h du dv hR).congr_of_eventuallyEq
  filter_upwards [window_eventually du dv hR] with z hz
  exact diskMean_agree h (exists_window (u z) (v z)).choose_spec hz

include h in
theorem extend_eq {x y : ℂ} (hy : y.re < -20) : extend F x y = F x y :=
  diskMean_eq h (exists_window x y).choose_spec.1 hy

/-- Extend jointly continuous data holomorphic along entire curves on
the exterior tube. The extension agrees with the data on a common open
half-plane and is holomorphic along every entire curve. -/
theorem extension {F : ℂ → ℂ → ℂ}
    (h : ∀ x y : ℂ, (10 < |x.re| ∨ 10 < |y.re|) →
      (ContinuousAt (fun p : ℂ × ℂ => F p.1 p.2) (x,y) ∧
        ∀ (u v : ℂ → ℂ), Differentiable ℂ u → Differentiable ℂ v →
          ∀ t, u t = x → v t = y → DifferentiableAt ℂ (fun z => F (u z) (v z)) t)) :
    ∃ G : ℂ → ℂ → ℂ, (∀ u v : ℂ → ℂ, Differentiable ℂ u → Differentiable ℂ v →
      Differentiable ℂ (fun t => G (u t) (v t))) ∧
      ∀ x y : ℂ, y.re < -20 → G x y = F x y :=
  ⟨extend F,fun _ _ => extend_diff h,fun _ _ => extend_eq h⟩

end RamifiedSiegelSeries.Hartogs

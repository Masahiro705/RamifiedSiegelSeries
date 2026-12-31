module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Holomorphic dependence of a boundary mean

On a compact product of a closed parameter disk with the unit circle,
joint continuity gives a uniform bound. The Cauchy estimate on disks of
half the radius then dominates the parameter derivative. Its boundary
measurability follows directly by passing to the limit of slopes.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hartogs
open Metric Real Filter Topology MeasureTheory

def mean (f : ℂ → ℂ) : ℂ := circleAverage f 0 1

theorem mean_eq {f : ℂ → ℂ} (h : ∀ t : ℂ, ‖t‖ ≤ 1 → DifferentiableAt ℂ f t) :
    mean f = f 0 := by
  have hf : DifferentiableOn ℂ f (closedBall 0 |(1:ℝ)|) := by
    intro t ht
    exact (h _ (by simpa [mem_closedBall] using ht)).differentiableWithinAt
  exact (hf.diffContOnCl_ball (Set.Subset.refl _)).circleAverage

theorem mean_congr {f g : ℂ → ℂ} (h : ∀ t : ℂ, ‖t‖ = 1 → f t = g t) :
    mean f = mean g :=
  circleAverage_congr_sphere fun t ht => h t (by simpa [mem_sphere] using ht)

private theorem deriv_measurable {F : ℂ → ℝ → ℂ} {x : ℂ}
    (hc : ∀ᶠ y in 𝓝 x, Continuous (F y))
    (hd : ∀ θ, DifferentiableAt ℂ (fun z => F z θ) x) :
    Measurable (fun θ => deriv (fun z => F z θ) x) := by
  classical
  let Q := fun (y : ℂ) (θ : ℝ) =>
    if Continuous (F y) then slope (fun z => F z θ) x y else 0
  apply measurable_of_tendsto_metrizable' (f := Q) (𝓝[≠] x)
  · intro y
    by_cases hy : Continuous (F y)
    · simp only [Q,ite_eq_left hy,slope_def_field]
      exact ((hy.sub hc.self_of_nhds).div_const _).measurable
    · simp only [Q,ite_eq_right hy]
      exact measurable_const
  · refine tendsto_pi_nhds.mpr fun θ => ?_
    apply (hasDerivAt_iff_tendsto_slope.mp (hd θ).hasDerivAt).congr'
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds] with y hy
    exact (ite_eq_left hy).symm

variable {G : ℂ → ℂ → ℂ} {x : ℂ}

theorem mean_diff
    (h : ∀ t : ℂ, ‖t‖ = 1 → ContinuousAt (fun p : ℂ × ℂ => G p.1 p.2) (x,t))
    (ho : ∀ᶠ y in 𝓝 x, ∀ t : ℂ, ‖t‖ = 1 →
      ContinuousAt (fun p : ℂ × ℂ => G p.1 p.2) (y,t) ∧
        DifferentiableAt ℂ (fun z => G z t) y) :
    DifferentiableAt ℂ (fun y => mean (G y)) x := by
  let F := fun (y : ℂ) (θ : ℝ) => G y (circleMap 0 1 θ)
  let D := fun (y : ℂ) (θ : ℝ) => deriv (fun z => F z θ) y
  have hu (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have cont {y : ℂ} (hy : ∀ t : ℂ, ‖t‖ = 1 →
      ContinuousAt (fun p : ℂ × ℂ => G p.1 p.2) (y,t)) : Continuous (F y) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hy _ (hu θ)).comp (f := fun u => (y,circleMap 0 1 u))
      (continuousAt_const.prodMk (continuous_circleMap _ _).continuousAt)
  have hc : ∀ᶠ y in 𝓝 x, Continuous (F y) :=
    ho.mono fun _ hy => cont fun t ht => (hy t ht).1
  have hm : Measurable (D x) := deriv_measurable hc fun θ => (ho.self_of_nhds _ (hu θ)).2
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.eventually_iff.mp ho
  have hc' : ContinuousOn (fun p : ℂ × ℂ => G p.1 p.2)
      (closedBall x r ×ˢ sphere (0:ℂ) 1) := fun ⟨y,t⟩ hyt =>
    (hball hyt.1 t (by simpa [mem_sphere] using hyt.2)).1.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod
    (isCompact_sphere (0:ℂ) 1)).exists_bound_of_continuousOn hc'
  have hd (θ : ℝ) : DifferentiableOn ℂ (fun z => F z θ) (closedBall x r) :=
    fun _ hy => (hball hy _ (hu θ)).2.differentiableWithinAt
  have hr' : 0 < r/2 := half_pos hr
  have hD (θ : ℝ) (y : ℂ) (hy : y ∈ closedBall x (r/2)) : ‖D y θ‖ ≤ C / (r/2) := by
    have hs : closedBall y (r/2) ⊆ closedBall x r :=
      closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'
      ((hd θ).diffContOnCl_ball hs) fun z hz =>
        hC (z,circleMap 0 1 θ) ⟨hs (sphere_subset_closedBall hz),circleMap_mem_sphere _ zero_le_one _⟩
  have he := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2*π) (F := F) (F' := D) (bound := fun _ => C / (r/2))
    (closedBall_mem_nhds x hr') (hc.mono fun _ hy => hy.aestronglyMeasurable)
    ((cont h).intervalIntegrable _ _) hm.aestronglyMeasurable
    (.of_forall fun θ _ => hD θ) intervalIntegrable_const
    (.of_forall fun θ _ y hy => (hball (closedBall_subset_closedBall
      (half_le_self hr.le) hy) _ (hu θ)).2.hasDerivAt)
  exact he.2.differentiableAt.const_smul ((2*π)⁻¹)

theorem mean_diff'
    (h : ∀ t : ℂ, ‖t‖ = 1 → DifferentiableAt ℂ (fun p : ℂ × ℂ => G p.1 p.2) (x,t))
    (ho : ∀ᶠ y in 𝓝 x, ∀ t : ℂ, ‖t‖ = 1 →
      DifferentiableAt ℂ (fun p : ℂ × ℂ => G p.1 p.2) (y,t)) :
    DifferentiableAt ℂ (fun y => mean (G y)) x := by
  refine mean_diff (fun t ht => (h t ht).continuousAt) ?_
  filter_upwards [ho] with y hy
  intro t ht
  exact ⟨(hy t ht).continuousAt,(hy t ht).comp y (f := fun z => (z,t)) (by fun_prop)⟩

end RamifiedSiegelSeries.Hartogs

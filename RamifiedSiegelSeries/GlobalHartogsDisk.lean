module

public import RamifiedSiegelSeries.GlobalHartogsIntegral

/-!
# Parabolic disks in the exterior of a real box

The disks have the form (x+Rt, y+Rt²). If the first real coordinate
is small, the square of Re t is small compared with 1/R. On the unit
circle this forces the second real coordinate far to the left. When the
center is sufficiently far to the left the same conclusion holds on
the entire disk.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hartogs
open Complex Filter Topology

abbrev ExteriorRegular (F : ℂ → ℂ → ℂ) :=
  ∀ x y : ℂ, (10 < |x.re| ∨ 10 < |y.re|) →
    (ContinuousAt (fun p : ℂ × ℂ => F p.1 p.2) (x,y) ∧
      ∀ (u v : ℂ → ℂ), Differentiable ℂ u → Differentiable ℂ v →
        ∀ t, u t = x → v t = y → DifferentiableAt ℂ (fun z => F (u z) (v z)) t)

def window (R : ℝ) (x y : ℂ) := 4*(|x.re| + 10)^2 < R ∧ y.re + 11 < R

def diskMean (F : ℂ → ℂ → ℂ) (R : ℝ) (x y : ℂ) :=
  mean (fun t => F (x + R*t) (y + R*t^2))

variable {R : ℝ} {x y t : ℂ}

theorem window_pos (hx : 4*(|x.re| + 10)^2 < R) : 0 < R :=
  lt_of_le_of_lt (by positivity) hx

theorem disk_small (hx : 4*(|x.re| + 10)^2 < R)
    (ht : |(x + R*t).re| ≤ 10) : 4*R*t.re^2 < 1 := by
  have hr := window_pos hx
  have hh : |x.re + R*t.re| ≤ 10 := by simpa using ht
  have he : |R*t.re| ≤ |x.re|+10 := by
    have hl := abs_sub (x.re+R*t.re) x.re
    rw [add_sub_cancel_left] at hl
    linarith
  have hs := sq_le_sq' (abs_le.mp he).1 (abs_le.mp he).2
  apply lt_of_mul_lt_mul_left _ hr.le
  nlinarith

theorem boundary (h : window R x y) (ht : ‖t‖ = 1) :
    10 < |(x+R*t).re| ∨ 10 < |(y+R*t^2).re| := by
  by_cases hh : 10 < |(x+R*t).re|
  · exact Or.inl hh
  have hs := disk_small h.1 (not_lt.mp hh)
  have hn : t.re*t.re + t.im*t.im = 1 := by
    rw [← normSq_apply,← Complex.sq_norm,ht,one_pow]
  right
  apply lt_of_lt_of_le _ (neg_le_abs _)
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sq]
  nlinarith [congrArg (fun r => R*r) hn,h.2]

theorem interior (hx : 4*(|x.re| + 10)^2 < R) (hy : y.re < -20) (t : ℂ) :
    10 < |(x+R*t).re| ∨ 10 < |(y+R*t^2).re| := by
  by_cases hh : 10 < |(x+R*t).re|
  · exact Or.inl hh
  have hs := disk_small hx (not_lt.mp hh)
  right
  apply lt_of_lt_of_le _ (neg_le_abs _)
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sq]
  nlinarith [mul_nonneg (window_pos hx).le (sq_nonneg t.im)]

variable {F : ℂ → ℂ → ℂ} (h : ExteriorRegular F)
    {u v : ℂ → ℂ} (du : Differentiable ℂ u) (dv : Differentiable ℂ v)

include du dv in
theorem window_eventually (hw : window R (u t) (v t)) :
    ∀ᶠ z in 𝓝 t, window R (u z) (v z) := by
  have h₁ : Continuous (fun z => 4*(|(u z).re|+10)^2) := by
    have := du.continuous
    fun_prop
  have h₂ : Continuous (fun z => (v z).re+11) := by
    have := dv.continuous
    fun_prop
  exact (h₁.continuousAt.eventually_lt continuousAt_const hw.1).and
    (h₂.continuousAt.eventually_lt continuousAt_const hw.2)

include h in
theorem diskMean_eq (hx : 4*(|x.re|+10)^2 < R) (hy : y.re < -20) :
    diskMean F R x y = F x y := by
  have he := mean_eq (f := fun t => F (x + R*t) (y + R*t^2))
    (fun t _ => (h _ _ (interior hx hy t)).2 (fun z => x+R*z) (fun z => y+R*z^2)
      (by fun_prop) (by fun_prop) t rfl rfl)
  simpa [diskMean] using he

include h du dv in
theorem diskMean_diff (hw : window R (u t) (v t)) :
    DifferentiableAt ℂ (fun z => diskMean F R (u z) (v z)) t := by
  let P := fun p : ℂ × ℂ => (u p.1 + R*p.2,v p.1 + R*p.2^2)
  have hp : Continuous P := by
    have := du.continuous
    have := dv.continuous
    unfold P
    fun_prop
  let G := fun z w => F (u z + R*w) (v z + R*w^2)
  have hc (z : ℂ) (hz : window R (u z) (v z)) (w : ℂ) (hw : ‖w‖ = 1) :
      ContinuousAt (fun p : ℂ × ℂ => G p.1 p.2) (z,w) :=
    (h _ _ (boundary hz hw)).1.comp (x := (z,w)) (f := P) hp.continuousAt
  refine mean_diff (G := G) (hc t hw) ?_
  filter_upwards [window_eventually du dv hw] with z hz
  intro w hw'
  exact ⟨hc z hz w hw',(h _ _ (boundary hz hw')).2 (fun q => u q+R*w)
    (fun q => v q+R*w^2) (du.add_const _) (dv.add_const _) z rfl rfl⟩

end RamifiedSiegelSeries.Hartogs

module

public import RamifiedSiegelSeries.GlobalLineSeries

/-!
# Entire factors for the rank-two spherical functional equation

The even polynomial d clears the two poles of the shifted completed
zeta factor. The extra factor in the resulting three-term product
is itself entire and invariant under s ↦ 3/2 - s.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex

def d (u : ℂ) := u^2 * (1/4-u^2)

def Z (u : ℂ) := u*(u-1/2)/4 *
  ((1+2*u)*(1-(1+2*u))*completedRiemannZeta₀ (1+2*u) - 1)

theorem d_neg (u : ℂ) : d (-u) = d u := by simp [d]

theorem d_diff : Differentiable ℂ d := by unfold d; fun_prop

theorem Z_diff : Differentiable ℂ Z := by
  unfold Z
  have hd := differentiable_completedZeta₀
  fun_prop

theorem Z_completed {u : ℂ} (hu : 1+2*u ≠ 0) :
    Z u = d u * completedRiemannZeta (1+2*u) := by
  by_cases hz : u = 0
  · simp [hz,Z,d]
  have h1 : 1 - (1+2*u) ≠ 0 := by
    rw [show 1 - (1+2*u) = -(2*u) from by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hz)
  have clear {x : ℂ} (hx : x ≠ 0) (hx' : 1-x ≠ 0) :
      x * (1-x) * completedRiemannZeta₀ x - 1 = x * (1-x) * completedRiemannZeta x := by
    rw [completedRiemannZeta_eq]
    field_simp
    ring
  rw [Z,d,clear hu h1]
  ring

theorem zetaFactor_completed {a : ℂ} (ha : 1 < a.re) :
    zetaFactor a = completedRiemannZeta (2*a) := by
  have hn : 2*a ≠ 0 := ne_zero_of_one_lt_re (by rw [two_mul,add_re]; linarith)
  have h := right_ne_zero_of_mul (show riemannZeta (2*a) * arch a ≠ 0 from zetaFactor_ne ha)
  rw [zetaFactor,riemannZeta_def_of_ne_zero hn,show Gammaℝ (2*a) = arch a from by
    rw [Gammaℝ,arch,show -(2*a)/2 = -a from by ring,show 2*a/2 = a from by ring],
    div_mul_cancel₀ _ h]

theorem Z_eq {a : ℂ} (ha : 1 < a.re) :
    Z (a-1/2) = d (a-1/2) * zetaFactor a := by
  have h : 1 + 2*(a-1/2) = 2*a := by ring
  rw [Z_completed (by rw [h]; exact ne_zero_of_one_lt_re (by rw [two_mul,add_re]; linarith)),
    h,zetaFactor_completed ha]

theorem d_ne {u : ℂ} (h : 1/2 < u.re) : d u ≠ 0 := by
  have h₀ : u ≠ 0 := by intro he; rw [he,zero_re] at h; linarith
  have h₁ : 1/2 - u ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at h
    norm_num at h
  have h₂ : 1/2 + u ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
    linarith
  rw [d,show 1/4-u^2 = (1/2-u)*(1/2+u) from by ring]
  exact mul_ne_zero (pow_ne_zero _ h₀) (mul_ne_zero h₁ h₂)

theorem Z_ne {u : ℂ} (h : 1/2 < u.re) : Z u ≠ 0 := by
  have ha : 1 < (u+1/2).re := by norm_num; linarith
  have he := Z_eq ha
  rw [add_sub_cancel_right] at he
  rw [he]
  exact mul_ne_zero (d_ne h) (zetaFactor_ne ha)

def siegelFactor (s : ℂ) := Z (s-1)*Z (s-1/2)*Z (2*s-3/2)

theorem siegelFactor_ne {s : ℂ} (h : 3/2 < s.re) : siegelFactor s ≠ 0 := by
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply Z_ne
      norm_num
      linarith
    · apply Z_ne
      norm_num
      linarith
  · apply Z_ne
    rw [two_mul]
    norm_num
    linarith

theorem siegelFactor_diff : Differentiable ℂ siegelFactor := by
  unfold siegelFactor
  have h := Z_diff
  fun_prop

theorem quotient_meromorphic {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    Meromorphic (fun s => H s / siegelFactor s) :=
  fun s => (hH.analyticAt s).meromorphicAt.div (siegelFactor_diff.analyticAt s).meromorphicAt

def extraFactor (s : ℂ) := d (s-1/2) * d (2*s-3/2) * Z (s-1)

theorem extraFactor_diff : Differentiable ℂ extraFactor := by
  unfold extraFactor
  have h := Z_diff
  have hd := d_diff
  fun_prop

theorem extraFactor_reflect (s : ℂ) : extraFactor (3/2-s) = extraFactor s := by
  unfold extraFactor Z d
  rw [show 1+2*(3/2-s-1) = 1-(1+2*(s-1)) from by ring,completedRiemannZeta₀_one_sub]
  ring

def standardFactor (s : ℂ) := completedRiemannZeta (2*s) * completedRiemannZeta (4*s-2)

theorem siegelFactor_standard {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1/2) :
    siegelFactor s = extraFactor s * standardFactor s := by
  have h : 1+2*(s-1/2) = 2*s := by ring
  have h' : 1+2*(2*s-3/2) = 4*s-2 := by ring
  have hn : 4*s-2 ≠ 0 := by
    rw [show 4*s-2 = 4*(s-1/2) from by ring]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h₁)
  rw [siegelFactor,Z_completed (show 1+2*(s-1/2) ≠ 0 by
      rw [h]; exact mul_ne_zero (by norm_num) h₀),
    Z_completed (show 1+2*(2*s-3/2) ≠ 0 by rwa [h']),h,h',extraFactor,standardFactor]
  ring

theorem siegelFactor_cross {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1/2)
    (h₂ : s ≠ 1) (h₃ : s ≠ 3/2) :
    siegelFactor s * standardFactor (3/2-s) = siegelFactor (3/2-s) * standardFactor s := by
  have hr : 3/2-s ≠ 1/2 := by
    intro he
    apply h₂
    linear_combination -he
  rw [siegelFactor_standard h₀ h₁,siegelFactor_standard (sub_ne_zero.mpr h₃.symm) hr,
    extraFactor_reflect]
  ring

open Filter Topology

theorem standardFactor_meromorphic : Meromorphic standardFactor := by
  have h (f : ℂ → ℂ) (hf : Differentiable ℂ f) (s : ℂ) :
      MeromorphicAt (fun t => completedRiemannZeta (f t)) s := by
    simp_rw [completedRiemannZeta_eq]
    have hc := MeromorphicAt.const (1:ℂ) s
    have hu := (hf.analyticAt s).meromorphicAt
    exact (((differentiable_completedZeta₀.comp hf).analyticAt s).meromorphicAt.sub
      (hc.div hu)).sub (hc.div (hc.sub hu))
  exact fun s => (h (fun t => 2*t) (by fun_prop) s).mul
    (h (fun t => 4*t-2) (by fun_prop) s)

theorem quotient_reflection {H : ℂ → ℂ} (hH : ∀ s, H (3/2-s) = H s)
    {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1/2) (h₂ : s ≠ 1) (h₃ : s ≠ 3/2)
    (h : siegelFactor s ≠ 0) (h' : siegelFactor (3/2-s) ≠ 0) :
    standardFactor (3/2-s) * (H (3/2-s) / siegelFactor (3/2-s)) =
      standardFactor s * (H s / siegelFactor s) := by
  rw [hH,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff h' h]
  linear_combination H s * siegelFactor_cross h₀ h₁ h₂ h₃

private theorem isolated {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} (hz : f z ≠ 0) (s : ℂ) : ∀ᶠ t in 𝓝[≠] s, f t ≠ 0 := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun t _ => hf.analyticAt t
  refine (ha s trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
  have h : f = fun _ => 0 := ha.eq_of_eventuallyEq analyticOnNhd_const he
  exact hz (congrFun h z)

/-- The usual completed functional equation as an equality of germs,
including at the zeros of the auxiliary entire factors. -/
theorem quotient_reflection_germ {H : ℂ → ℂ} (hH : ∀ s, H (3/2-s) = H s) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, standardFactor (3/2-t) * (H (3/2-t) / siegelFactor (3/2-t)) =
      standardFactor t * (H t / siegelFactor t) := by
  have h (a : ℂ) : ∀ᶠ t in 𝓝[≠] s, t ≠ a := by
    by_cases he : s = a
    · subst a
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds
  have hn := isolated siegelFactor_diff (siegelFactor_ne (s := 2) (by norm_num)) s
  have hr := isolated (f := fun t => siegelFactor (3/2-t))
    (siegelFactor_diff.comp (show Differentiable ℂ (fun t : ℂ => 3/2-t) by fun_prop))
    (z := -1) (siegelFactor_ne (by norm_num)) s
  filter_upwards [h 0,h (1/2),h 1,h (3/2),hn,hr] with t h₀ h₁ h₂ h₃ ht ht'
  exact quotient_reflection hH h₀ h₁ h₂ h₃ ht ht'

end RamifiedSiegelSeries.Spherical.Flag

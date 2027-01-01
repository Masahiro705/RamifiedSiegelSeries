module

public import RamifiedSiegelSeries.GlobalSharpUpper

/-! # Absolute and locally uniform convergence of spherical Siegel series -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Metric

variable {n : ℕ} {H : Matrix (Choice n) (Choice n) ℝ} {s : ℂ}

theorem summable (hH : H.PosDef) (hs : ((n : ℝ)+1)/2 < s.re) :
    Summable (fun v : oriented n => summand H s v.val) :=
  Summable.of_norm_bounded (sharp_sufficient hH hs)
    (fun v => (norm_summand hH (lt_of_le_of_lt (by positivity) hs) v.val).le)

private theorem strip_majorant (hH : H.PosDef) {a b : ℝ}
    (ha : ((n : ℝ)+1)/2 < a) (hb : a < b) :
    ∃ u : oriented n → ℝ, Summable u ∧
      ∀ (v : oriented n) (w : ℂ), a < w.re ∧ w.re < b → ‖summand H w v.val‖ ≤ u v := by
  have hs := (sharp_sufficient hH ha).add (sharp_sufficient hH (ha.trans hb))
  refine ⟨_,hs,?_⟩
  intro v w hw
  have hw0 : 0 < w.re := (lt_of_le_of_lt (by positivity) ha).trans hw.1
  rw [norm_summand hH hw0]
  change _ ≤ height H v.val ^ (-a) + height H v.val ^ (-b)
  rcases (height_nonneg hH v.val).eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (neg_ne_zero.mpr hw0.ne')]
    positivity
  rcases le_total 1 (height H v.val) with hx|hx
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hx
      (neg_le_neg hw.1.le)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge h hx (neg_le_neg hw.2.le))


/-- Bounded weights, for instance from a quadratic character on a level
stratum. They may vanish outside the stratum. -/
def weighted (w : oriented n → ℂ) (H : Matrix (Choice n) (Choice n) ℝ) (s : ℂ) : ℂ :=
  ∑' v : oriented n, w v * summand H s v.val

theorem weighted_one (H : Matrix (Choice n) (Choice n) ℝ) :
    weighted (fun _ => 1) H = eisenstein H := by
  funext s
  simp [weighted,eisenstein]

theorem summable_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1) (hH : H.PosDef)
    (hs : ((n : ℝ)+1)/2 < s.re) :
    Summable (fun v : oriented n => w v * summand H s v.val) := by
  refine Summable.of_norm_bounded (summable hH hs).norm fun v => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw v)

private theorem strip_majorant_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    (hH : H.PosDef) {a b : ℝ}
    (ha : ((n : ℝ)+1)/2 < a) (hb : a < b) :
    ∃ u : oriented n → ℝ, Summable u ∧
      ∀ (v : oriented n) (s : ℂ), a < s.re ∧ s.re < b → ‖w v * summand H s v.val‖ ≤ u v := by
  obtain ⟨u,hu,h⟩ := strip_majorant hH ha hb
  refine ⟨u,hu,fun v s hs => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw v)).trans (h v s hs)

/-- Uniform convergence on every vertical strip strictly to the right of
the stated abscissa, with no bound on the imaginary part. -/
theorem uniform_strip_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    (hH : H.PosDef) {a b : ℝ}
    (ha : ((n : ℝ)+1)/2 < a) (hb : a < b) :
    TendstoUniformlyOn
      (fun t : Finset (oriented n) => fun s => ∑ v ∈ t, w v * summand H s v.val)
      (weighted w H) Filter.atTop {s : ℂ | a < s.re ∧ s.re < b} := by
  obtain ⟨u,hu,hw'⟩ := strip_majorant_weighted w hw hH ha hb
  exact tendstoUniformlyOn_tsum (f := fun v : oriented n => fun s => w v * summand H s v.val) hu hw'

theorem differentiableOn_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    (hH : H.PosDef) :
    DifferentiableOn ℂ (weighted w H) {s | ((n : ℝ)+1)/2 < s.re} := by
  intro s hs
  obtain ⟨a,ha,has⟩ := exists_between (show ((n : ℝ)+1)/2 < s.re from hs)
  obtain ⟨b,hb⟩ := exists_gt s.re
  obtain ⟨u,hu,hw'⟩ := strip_majorant_weighted w hw hH ha (has.trans hb)
  let U := {w : ℂ | a < w.re ∧ w.re < b}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hd : DifferentiableOn ℂ (weighted w H) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun v : oriented n => fun s => w v * summand H s v.val) hu ?_ hU hw'
    intro v
    refine (differentiable_const (w v)).differentiableOn.mul (differentiableOn_id.neg.const_cpow (.inr ?_))
    intro w h
    have hpos : 0 < w.re := (lt_of_le_of_lt (by positivity) ha).trans h.1
    exact neg_ne_zero.mpr (show w ≠ 0 by intro he; simp [he] at hpos)
  exact (hd.differentiableAt (hU.mem_nhds ⟨has,hb⟩)).differentiableWithinAt


theorem uniform_strip (hH : H.PosDef) {a b : ℝ}
    (ha : ((n : ℝ)+1)/2 < a) (hb : a < b) :
    TendstoUniformlyOn
      (fun t : Finset (oriented n) => fun s => ∑ v ∈ t, summand H s v.val)
      (eisenstein H) Filter.atTop {s : ℂ | a < s.re ∧ s.re < b} := by
  simpa only [one_mul,weighted_one] using
    uniform_strip_weighted (fun _ => 1) (by simp) hH ha hb

theorem differentiableOn_eisenstein (hH : H.PosDef) :
    DifferentiableOn ℂ (eisenstein H) {s | ((n : ℝ)+1)/2 < s.re} := by
  rw [← weighted_one]
  exact differentiableOn_weighted (fun _ => 1) (by simp) hH

end RamifiedSiegelSeries.Spherical

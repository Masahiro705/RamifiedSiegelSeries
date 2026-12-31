module

public import RamifiedSiegelSeries.GlobalEisenstein

/-!
# Bounded twists of the planar Gaussian

These estimates apply in particular to coefficients periodic modulo a
prime. A vanishing coefficient at zero removes the constant term at
infinity. The Mellin formula retains the dilation explicitly.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex Asymptotics Filter Set
open scoped UpperHalfPlane Topology

def twisted (z : ℍ) (a : Coord → ℂ) (t : ℝ) : ℂ := ∑' v, a v * (gauss z t v : ℂ)

def scaled (z : ℍ) (a : Coord → ℂ) (r : ℝ) (t : ℝ) := twisted z a (t/r)

def leftTwist (p : ℕ) (χ : ZMod p → ℂ) (v : Coord) := χ (v 0)

def rightTwist (p : ℕ) (χ : ZMod p → ℂ) (v : Coord) := χ (v 1)

def twistedSum (z : ℍ) (a : Coord → ℂ) (s : ℂ) := ∑' v, a v * term z s v

variable (z : ℍ) {a : Coord → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) {r t : ℝ} (hr : 0 < r)
    (h0 : a 0 = 0)

include ha

theorem twisted_bound (t : ℝ) (v : Coord) : ‖a v * (gauss z t v : ℂ)‖ ≤ gauss z t v := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,gauss,Real.abs_exp]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (ha v)

theorem twisted_summable (ht : 0 < t) :
    Summable (fun v => a v * (gauss z t v : ℂ)) :=
  (summable_gauss z ht).of_norm_bounded (twisted_bound z ha t)

theorem twisted_continuous : ContinuousOn (twisted z a) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have ht' : 0 < t/2 := half_pos ht
  have h : ContinuousOn (twisted z a) (Ioi (t/2)) := by
    apply continuousOn_tsum (fun v => by unfold gauss; fun_prop) (summable_gauss z ht')
    intro v u hu
    refine (twisted_bound z ha u v).trans ?_
    rw [gauss,gauss,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_of_lt hu)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (height_nonneg z v))
  exact h.continuousAt (Ioi_mem_nhds (by linarith))

include hr

theorem scaled_continuous : ContinuousOn (scaled z a r) (Ioi 0) :=
  (twisted_continuous z ha).comp (continuousOn_id.div_const r)
    (fun _ ht => div_pos ht hr)

include h0

theorem scaled_decay (b : ℝ) :
    scaled z a r =O[atTop] (fun t : ℝ => t^b) := by
  let c := π * lower z / 2
  have hc : 0 < c := by have := lower_pos z; unfold c; positivity
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop (div_pos hc hr) b).isBigO
  refine isBigO_iff.mpr ⟨∑' v, gauss z 1 v, ?_⟩
  filter_upwards [eventually_ge_atTop (2*r)] with t ht
  have ht' : 2 ≤ t/r := (le_div_iff₀ hr).mpr ht
  rw [scaled,twisted,Real.norm_eq_abs,Real.abs_exp,show -(c/r)*t = -c*(t/r) by ring]
  apply tsum_of_norm_bounded ((summable_gauss z zero_lt_one).hasSum.mul_right (rexp (-c*(t/r))))
  intro v
  by_cases hv : v = 0
  · simp only [hv,h0,zero_mul,norm_zero,gauss]
    positivity
  refine (twisted_bound z ha _ _).trans ?_
  rw [gauss,gauss,← Real.exp_add,Real.exp_le_exp]
  unfold c
  have hh := mul_le_mul_of_nonneg_right (height_bound z hv) (show 0 ≤ t/r by linarith)
  have hk := mul_le_mul_of_nonneg_left ht' (height_nonneg z v)
  nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le, mul_le_mul_of_nonneg_left hk Real.pi_pos.le]

omit hr in
theorem twisted_mellin {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v => a v * term z s v) (mellin (twisted z a) s) := by
  have h := hasSum_mellin_pi_mul₀ (a := a) (height_nonneg z)
    (show 0 < s.re by linarith) (F := twisted z a)
  have hh : Summable (fun v => ‖a v‖ / height z v ^ s.re) :=
    (summable_height z hs).of_nonneg_of_le
      (fun v => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (height_nonneg z v) _))
      (fun v => div_le_div_of_nonneg_right (ha v) (Real.rpow_nonneg (height_nonneg z v) _))
  refine (h ?_ hh).congr_fun (fun v => ?_)
  · intro t ht
    refine (twisted_summable z ha ht).hasSum.congr_fun (fun v => ?_)
    by_cases hv : v = 0
    · simp [hv,h0]
    rw [ite_eq_right ((height_eq z).not.mpr hv)]
    rfl
  unfold term
  ring

theorem scaled_mellin {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v => a v * term z s v) ((r:ℂ)^(-s) * mellin (scaled z a r) s) := by
  have he : scaled z a r = fun t => twisted z a (t*r⁻¹) := by
    funext t
    rw [scaled,div_eq_mul_inv]
  rw [he,mellin_comp_mul_right _ _ (inv_pos.mpr hr),smul_eq_mul,ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hr.le,mul_inv_cancel_left₀]
  · exact twisted_mellin z ha h0 hs
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hr.ne'))

end RamifiedSiegelSeries.Elliptic

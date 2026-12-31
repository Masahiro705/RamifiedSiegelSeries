module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.Analysis.Meromorphic.Basic

/-! # The unimodular planar Gaussian attached to an arbitrary point of ℍ -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex Real Set MeasureTheory Asymptotics Filter EisensteinSeries
open scoped UpperHalfPlane Topology

abbrev Coord := Fin 2 → ℤ
variable (z : ℍ)

def height (v : Coord) : ℝ := ‖v 0 * (z:ℂ) + v 1‖^2 / z.im

theorem height_row (c d : ℤ) :
    height z ![c,d] = ((d:ℝ) + (c:ℝ)*z.re)^2 / z.im + (c:ℝ)^2*z.im := by
  have hy := z.im_pos
  simp [height,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  field_simp
  ring

def lower : ℝ := (r z)^2 / z.im

theorem lower_pos : 0 < lower z := div_pos (sq_pos_of_pos (r_pos z)) z.im_pos

theorem height_bound {v : Coord} (hv : v ≠ 0) : lower z ≤ height z v := by
  have hn : 1 ≤ ‖v‖ := by
    rw [norm_eq_max_natAbs]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show max (v 0).natAbs (v 1).natAbs ≠ 0 by
      intro h
      apply hv
      have h0 : v 0 = 0 := Int.natAbs_eq_zero.mp (by omega)
      have h1 : v 1 = 0 := Int.natAbs_eq_zero.mp (by omega)
      ext i
      fin_cases i <;> simp [h0,h1])
  have hh := (le_mul_of_one_le_right (r_pos z).le hn).trans (r_mul_max_le z hv)
  unfold lower height
  gcongr
  · exact (r_pos z).le

theorem height_pos {v : Coord} (hv : v ≠ 0) : 0 < height z v :=
  (lower_pos z).trans_le (height_bound z hv)

@[simp] theorem height_zero : height z 0 = 0 := by simp [height]

@[simp] theorem height_eq {v : Coord} : height z v = 0 ↔ v = 0 :=
  ⟨fun h => by_contra fun hv => (height_pos z hv).ne' h,fun h => h ▸ height_zero z⟩

theorem height_nonneg (v : Coord) : 0 ≤ height z v :=
  div_nonneg (sq_nonneg _) z.im_pos.le

theorem summable_height {a : ℝ} (ha : 1 < a) :
    Summable (fun v => 1 / (height z v)^a) := by
  have hh := summable_one_div_norm_rpow (k := (2:ℕ)*a) (by push_cast; linarith)
  refine (hh.mul_left ((z.im)^a * (r z)^(-((2:ℕ)*a)))).of_nonneg_of_le
    (fun v => by have := height_nonneg z v; positivity) ?_
  intro v
  rw [height,Real.div_rpow (sq_nonneg _) z.im_pos.le,← Real.rpow_natCast_mul (norm_nonneg _),
    one_div,inv_div,div_eq_mul_inv,← Real.rpow_neg (norm_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (summand_bound z (by push_cast; linarith) v)
    (Real.rpow_nonneg z.im_pos.le _)

def gauss (t : ℝ) (v : Coord) : ℝ := rexp (-π * height z v * t)

theorem summable_gauss {t : ℝ} (ht : 0 < t) : Summable (gauss z t) := by
  have H := (summable_height z (by norm_num : (1:ℝ) < 2)).mul_left ((2/(π*t))^2)
  refine Summable.of_nonneg_of_le (fun v => (Real.exp_pos _).le) ?_
    (H.add (hasSum_ite_eq (0:Coord) (1:ℝ)).summable)
  intro v
  by_cases hv : v = 0
  · simp [hv,gauss]
  have h := height_pos z hv
  simp only [gauss,hv,ite_false,add_zero,Real.rpow_two]
  let u := π * height z v * t / 2
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ rexp u := by linarith [Real.add_one_le_exp u]
  rw [show -π * height z v * t = -(u+u) by unfold u; ring,Real.exp_neg,
    Real.exp_add,← sq]
  refine (inv_anti₀ (by positivity : 0 < u^2) (pow_le_pow_left₀ hu.le hu' 2)).trans ?_
  exact le_of_eq (by unfold u; field_simp)

def theta (t : ℝ) : ℂ := ∑' v, (gauss z t v : ℂ)

theorem theta_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun v => (gauss z t v : ℂ)) (theta z t) :=
  (Complex.hasSum_ofReal.mpr (summable_gauss z ht).hasSum).summable.hasSum

theorem theta_sub {t : ℝ} (ht : 0 < t) :
    HasSum (fun v => if v = (0:Coord) then (0:ℂ) else (gauss z t v : ℂ)) (theta z t - 1) := by
  simpa [gauss] using hasSum_ite_sub_hasSum (theta_sum z ht) 0

theorem theta_continuous : ContinuousOn (theta z) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have ht' : 0 < t/2 := half_pos ht
  have h : ContinuousOn (theta z) (Ioi (t/2)) := by
    apply continuousOn_tsum (fun v => by unfold gauss; fun_prop) (summable_gauss z ht')
    intro v u hu
    simp only [gauss,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_of_lt hu)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (height_nonneg z v))
  exact h.continuousAt (Ioi_mem_nhds (by linarith))

theorem theta_decay (b : ℝ) :
    (fun t => theta z t - 1) =O[atTop] (fun t : ℝ => t^b) := by
  let c := π * lower z / 2
  have hc : 0 < c := by have := lower_pos z; unfold c; positivity
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop hc b).isBigO
  refine isBigO_iff.mpr ⟨∑' v, gauss z 1 v, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  rw [← (theta_sub z (by linarith : 0 < t)).tsum_eq,Real.norm_eq_abs,Real.abs_exp]
  apply tsum_of_norm_bounded ((summable_gauss z zero_lt_one).hasSum.mul_right (rexp (-c*t)))
  intro v
  by_cases hv : v = 0
  · simp [hv,gauss,(Real.exp_pos _).le]
  simp only [ite_eq_right hv,Complex.norm_real,gauss,Real.norm_eq_abs,Real.abs_exp,
    ← Real.exp_add,Real.exp_le_exp]
  unfold c
  have hh := mul_le_mul_of_nonneg_right (height_bound z hv) (show 0 ≤ t by linarith)
  have hk := mul_le_mul_of_nonneg_left ht (height_nonneg z v)
  nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le, mul_le_mul_of_nonneg_left hk Real.pi_pos.le]

end RamifiedSiegelSeries.Elliptic

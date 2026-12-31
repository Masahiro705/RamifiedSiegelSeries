module

public import RamifiedSiegelSeries.FlagBinary

/-!
# Shape-independent Mellin majorants for the twisted binary series

The positive kernel is the ordinary theta series at time t/p with its
origin removed. It dominates both pieces of the ramified inversion pair.
For t < 1 we compare with the inverted majorant at the opposite endpoint.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex MeasureTheory Set Filter
open scoped UpperHalfPlane Topology

namespace Majorant

variable (p : ℕ) [Fact p.Prime] (z : ℍ) {m t : ℝ} {s : ℂ}

def kernel (t : ℝ) := theta z (t / p) - 1

theorem pos (ht : 0 < t) : ∃ r : ℝ, 0 ≤ r ∧ theta z t - 1 = (r:ℂ) := by
  refine ⟨∑' v : Coord, if v = 0 then 0 else gauss z t v,tsum_nonneg ?_,?_⟩
  · intro v
    split
    · exact le_rfl
    exact (Real.exp_pos _).le
  rw [← (theta_sub z ht).tsum_eq,ofReal_tsum]
  apply tsum_congr
  intro v
  split <;> simp

theorem twist_le {a : Coord → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) (h0 : a 0 = 0) (ht : 0 < t) :
    ‖twisted z a t‖ ≤ ‖theta z t - 1‖ := by
  obtain ⟨r,hr,he⟩ := pos z ht
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have h : HasSum (fun v : Coord => if v = 0 then 0 else gauss z t v) r := by
    rw [← Complex.hasSum_ofReal,← he]
    apply (theta_sub z ht).congr_fun
    intro v
    split <;> simp
  apply tsum_of_norm_bounded h
  intro v
  by_cases hv : v = 0
  · simp [hv,h0]
  rw [ite_eq_right hv]
  exact twisted_bound z ha t v

theorem sublattice_le (ht : 0 < t) :
    ‖theta (dilate p z) t - 1‖ ≤ ‖kernel p z t‖ := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hd : 0 < t / p := div_pos ht hp
  have h : (theta (dilate p z) t).re ≤ (theta z (t/p)).re := by
    simp only [theta,← ofReal_tsum,ofReal_re]
    refine Summable.tsum_le_tsum_of_inj (fun v => (scale p v).val)
      (fun _ _ h => (scale_bijective p).injective (Subtype.ext h))
      (fun _ _ => (Real.exp_pos _).le) ?_ (summable_gauss _ ht) (summable_gauss _ hd)
    intro v
    rw [gauss,gauss,height_scale]
    exact le_of_eq (congrArg Real.exp (by field_simp))
  obtain ⟨r,hr,he⟩ := pos (dilate p z) ht
  rw [kernel,he,norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  apply le_trans _ (re_le_norm _)
  have hre := congrArg Complex.re he
  rw [sub_re,one_re,ofReal_re] at hre
  rw [sub_re,one_re,← hre]
  exact sub_le_sub h le_rfl

theorem moment (hm : 1 < m) :
    HasMellin (kernel p z) m ((p:ℂ)^(m:ℂ) * completed z m) := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hh : HasMellin (fun t => theta z t - 1) m (completed z m) :=
    (thetaPair z).hasMellin (by simpa [thetaPair] using hm)
  rw [show kernel p z = fun t => (fun u => theta z u - 1) ((p:ℝ)⁻¹*t) by
    funext t; simp [kernel,div_eq_mul_inv,mul_comm]]
  constructor
  · exact (MellinConvergent.comp_mul_left (f := fun t => theta z t - 1) (inv_pos.mpr hp)).mpr hh.1
  · rw [mellin_comp_mul_left (fun t => theta z t - 1) _ (inv_pos.mpr hp),hh.2,smul_eq_mul,
      ofReal_inv,Complex.inv_cpow_ofReal_nonneg hp.le,cpow_neg,inv_inv,ofReal_natCast]

theorem inverse_moment (hm : 1 < m) :
    HasMellin (fun t => kernel p z t⁻¹) (-m) ((p:ℂ)^(m:ℂ) * completed z m) := by
  have hh := moment p z hm
  constructor
  · simpa only [Real.rpow_neg_one] using
      (MellinConvergent.comp_rpow (f := kernel p z) (s := -(m:ℂ))
        (show (-1:ℝ) ≠ 0 by norm_num)).mpr (by simpa using hh.1)
  rw [mellin_comp_inv,neg_neg,hh.2]

theorem re_kernel (x : ℝ) {u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ((t:ℂ)^((x:ℂ)-1) • kernel p z u).re = t^(x-1) * ‖kernel p z u‖ := by
  obtain ⟨r,hr,he⟩ := pos z (div_pos hu (Nat.cast_pos.mpr (NeZero.pos p)))
  rw [kernel,he,smul_eq_mul,← ofReal_one,← ofReal_sub,← ofReal_cpow ht.le,
    ← ofReal_mul,ofReal_re,norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem strip (f : ℝ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hlarge : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ ‖kernel p z t‖)
    (hsmall : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ c * t⁻¹ * ‖kernel p z t⁻¹‖)
    (hm : 1 < m) (hl : 1-m ≤ s.re) (hr : s.re ≤ m) :
    ‖mellin f s‖ ≤ (1+c) * ((p:ℝ)^m * ‖completed z m‖) := by
  have hu := moment p z hm
  have hv := inverse_moment p z hm
  let u (t : ℝ) := (t:ℂ)^((m:ℂ)-1) • kernel p z t
  let v (t : ℝ) := (t:ℂ)^(((-m:ℝ):ℂ)-1) • kernel p z t⁻¹
  have iu : Integrable u (volume.restrict (Ioi 0)) := hu.1
  have iv : Integrable v (volume.restrict (Ioi 0)) := by
    unfold v; rw [ofReal_neg]; exact hv.1
  have h := norm_integral_le_of_norm_le (f := fun t : ℝ => (t:ℂ)^(s-1) • f t)
    (iu.re.add (iv.re.const_mul c)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simp only [Pi.add_apply,RCLike.re_to_complex,u,v,re_kernel p z _ ht' ht',
        re_kernel p z _ ht' (inv_pos.mpr ht')]
      rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re]
      rcases le_total 1 t with ht1|ht1
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
          (hlarge t ht') (norm_nonneg _) (by positivity)
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        calc
          _ ≤ t^(s.re-1) * (c*t⁻¹ * ‖kernel p z t⁻¹‖) :=
            mul_le_mul_of_nonneg_left (hsmall t ht') (by positivity)
          _ = c * (t^(s.re-1-1) * ‖kernel p z t⁻¹‖) := by
            rw [Real.rpow_sub_one ht'.ne' (s.re-1)]
            ring
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hc
            exact Real.rpow_le_rpow_of_exponent_ge ht' ht1 (by linarith))
  have eu : (∫ t in Ioi (0:ℝ), u t) = _ := hu.2
  have ev : (∫ t in Ioi (0:ℝ), v t) = (p:ℂ)^(m:ℂ) * completed z m := by
    unfold v; rw [ofReal_neg]; exact hv.2
  simp only [Pi.add_apply] at h
  rw [integral_add iu.re (iv.re.const_mul c),integral_const_mul,integral_re iu,
    integral_re iv,eu,ev,RCLike.re_to_complex,← one_add_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [norm_mul,norm_natCast_cpow_of_pos (NeZero.pos p),ofReal_re] using
    re_le_norm ((p:ℂ)^(m:ℂ)*completed z m)

end Majorant
end RamifiedSiegelSeries.Elliptic

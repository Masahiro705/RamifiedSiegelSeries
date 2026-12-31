module

public import RamifiedSiegelSeries.GlobalGaussian

/-!
# Poisson summation on horizontal rows of the planar theta series

After transforming the second coordinate the phase is bilinear and
symmetric in the remaining integer and the dual integer. Interchanging
these two coordinates gives the inversion law at an arbitrary point.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex HurwitzZeta MeasureTheory Set Filter
open scoped UpperHalfPlane Topology

variable (z : ℍ) {t : ℝ}

def kernel (t : ℝ) (c k : ℤ) : ℂ :=
  rexp (-π * (c:ℝ)^2 * (t*z.im)) *
    (cexp (2 * π * I * ((c:ℝ) * z.re : ℝ) * k) * rexp (-π * (k:ℝ)^2 * (1/(t/z.im))))

theorem rows (ht : 0 < t) (c : ℤ) :
    (∑' d : ℤ, (gauss z t ![c,d] : ℂ)) =
    ((1 / (t/z.im)^(1/2:ℝ) : ℝ) : ℂ) * ∑' k, kernel z t c k := by
  have hy := z.im_pos
  have h := hasSum_int_evenKernel ((c:ℝ)*z.re) (div_pos ht hy)
  have h' := hasSum_int_cosKernel ((c:ℝ)*z.re) (one_div_pos.mpr (div_pos ht hy))
  have he (d : ℤ) : gauss z t ![c,d] =
      rexp (-π * (c:ℝ)^2 * (t*z.im)) *
      rexp (-π * (d+(c:ℝ)*z.re)^2 * (t/z.im)) := by
    rw [gauss,height_row,← Real.exp_add]
    congr 1
    ring
  simp only [kernel,tsum_mul_left,h'.tsum_eq]
  simp only [he,ofReal_mul,tsum_mul_left,
    (Complex.hasSum_ofReal.mpr h).tsum_eq,evenKernel_functional_equation]
  ring

theorem kernel_summable (ht : 0 < t) :
    Summable (Function.uncurry (kernel z t)) := by
  have hy := z.im_pos
  have h (a : ℝ) (ha : 0 < a) : Summable (fun c : ℤ => rexp (-π * (c:ℝ)^2 * a)) := by
    simpa using (hasSum_int_evenKernel 0 ha).summable
  refine ((h _ (mul_pos ht hy)).mul_of_nonneg (h _ (one_div_pos.mpr (div_pos ht hy)))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).of_norm_bounded ?_
  rintro ⟨c,k⟩
  simp only [Function.uncurry,kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Real.abs_exp, Complex.norm_exp]
  simp

theorem theta_poisson (ht : 0 < t) :
    theta z t = ((1 / (t/z.im)^(1/2:ℝ) : ℝ) : ℂ) * ∑' c, ∑' k, kernel z t c k := by
  let e := (finTwoArrowEquiv ℤ).symm
  have h : Summable (fun v => (gauss z t (e v) : ℂ)) := (theta_sum z ht).summable.comp_injective e.injective
  rw [theta,← Equiv.tsum_eq e,h.tsum_prod,← tsum_mul_left]
  exact tsum_congr (rows z ht)

theorem kernel_swap (ht : 0 < t) (c k : ℤ) : kernel z (1/t) c k = kernel z t k c := by
    have hy := z.im_pos
    have he : (1/t)*z.im = 1/(t/z.im) := by field_simp
    have he' : 1/((1/t)/z.im) = t*z.im := by field_simp
    unfold kernel
    rw [he,he']
    push_cast
    rw [show 2 * (π:ℂ) * I * (c * (z.re:ℂ)) * k = 2 * π * I * (k * (z.re:ℂ)) * c by ring]
    ring

theorem scale_swap (ht : 0 < t) : 1 / ((1/t)/z.im)^(1/2:ℝ) = t * (1 / (t/z.im)^(1/2:ℝ)) := by
    have hy := z.im_pos
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_div (by positivity),
      Real.sqrt_div ht.le,Real.sqrt_div (by norm_num),Real.sqrt_one]
    have ht' := Real.sqrt_pos.mpr ht
    have hy' := Real.sqrt_pos.mpr hy
    field_simp
    nlinarith [Real.sq_sqrt ht.le]

theorem theta_inversion (ht : 0 < t) : theta z (1/t) = (t:ℂ) * theta z t := by
  rw [theta_poisson z (one_div_pos.mpr ht),theta_poisson z ht,scale_swap z ht,ofReal_mul,mul_assoc]
  simp_rw [kernel_swap z ht]
  rw [(kernel_summable z ht).tsum_comm]

end RamifiedSiegelSeries.Elliptic

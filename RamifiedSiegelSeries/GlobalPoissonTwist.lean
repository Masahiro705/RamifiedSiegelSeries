module

public import RamifiedSiegelSeries.GlobalPoissonShift
public import RamifiedSiegelSeries.GlobalTwist

/-!
# Fourier exchange of the two ramified cusps

The finite Fourier transform on the residue line is applied to the
shifted Poisson formula before exchanging the two integer coordinates.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex
open scoped UpperHalfPlane

variable (p : ℕ) [NeZero p] (z : ℍ) {t : ℝ} {χ : ZMod p → ℂ} {G : ℂ}
    (ha : ∀ a, ‖χ a‖ ≤ 1)
    (hg : ∀ k : ℤ, (∑ a, χ a * phase p a k) = χ k * G)

theorem twisted_rows {a : Coord → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) (ht : 0 < t) :
    twisted z a t = ∑' c : ℤ, ∑' d : ℤ, a ![c,d] * (gauss z t ![c,d] : ℂ) := by
  let e := (finTwoArrowEquiv ℤ).symm
  rw [twisted,← Equiv.tsum_eq e]
  exact ((twisted_summable z ha ht).comp_injective e.injective).tsum_prod

include ha hg in
theorem twisted_right_row (ht : 0 < t) (c : ℤ) :
    (∑' d : ℤ, χ d * (gauss (dilate p z) (t/p) ![c,d] : ℂ)) =
    ((1 / (t/z.im)^(1/2:ℝ) : ℝ) : ℂ) * G * ∑' k : ℤ, χ k * kernel z t c k := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hh := (twisted_summable (dilate p z) (a := rightTwist p χ) (fun _ => ha _)
    (div_pos ht hp)).comp_injective (i := fun d : ℤ => (![c,d] : Coord))
    (by intro i j h; exact congrFun h 1)
  let e := Equiv.ofBijective (joinDigit p) (joinDigit_bijective p)
  have hs : Summable (fun v : ZMod p × ℤ => χ (e v) *
      (gauss (dilate p z) (t/p) ![c,e v] : ℂ)) := hh.comp_injective e.injective
  have hφ (a : ZMod p) (_ : a ∈ Finset.univ) :
      Summable (fun k => χ a * (phase p a k * kernel z t c k)) := by
    apply Summable.mul_left
    refine (kernel_summable z ht).prod_factor c |>.norm.of_norm_bounded ?_
    intro k
    simp [phase_norm]
  rw [← Equiv.tsum_eq e,hs.tsum_prod,tsum_fintype]
  have he (a : ZMod p) (d : ℤ) : (e (a,d) : ZMod p) = a := joinDigit_cast p a d
  simp only [he,tsum_mul_left]
  change (∑ a : ZMod p, χ a * ∑' d, (gauss (dilate p z) (t/p)
    ![c,joinDigit p (a,d)] : ℂ)) = _
  simp_rw [shift_row p z ht,mul_left_comm (χ _)
    ((1 / (t/z.im)^(1/2:ℝ) : ℝ) : ℂ),← Finset.mul_sum]
  rw [mul_assoc _ G (∑' _, _)]
  simp_rw [← tsum_mul_left,← Summable.tsum_finsetSum hφ]
  simp only [← mul_assoc,← Finset.sum_mul,hg]
  simp_rw [mul_comm (χ _) G,mul_assoc,tsum_mul_left]

include ha hg in
theorem twisted_inversion (ht : 0 < t) :
    twisted (dilate p z) (rightTwist p χ) (t/p) =
      G * (t:ℂ)⁻¹ * twisted z (leftTwist p χ) (1/t) := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hc : Summable (Function.uncurry (fun c k : ℤ => χ k * kernel z t c k)) := by
    refine (kernel_summable z ht).norm.of_norm_bounded ?_
    rintro ⟨c,k⟩
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (ha _))
  rw [twisted_rows (a := rightTwist p χ) _ (fun _ => ha _) (div_pos ht hp),
    twisted_rows (a := leftTwist p χ) _ (fun _ => ha _) (one_div_pos.mpr ht)]
  change (∑' c : ℤ, ∑' d : ℤ, χ d * (gauss (dilate p z) (t/p) ![c,d] : ℂ)) =
    _ * (∑' c : ℤ, ∑' d : ℤ, χ c * (gauss z (1/t) ![c,d] : ℂ))
  simp_rw [twisted_right_row p z ha hg ht,tsum_mul_left,rows z (one_div_pos.mpr ht),
    kernel_swap z ht,scale_swap z ht,ofReal_mul]
  simp_rw [mul_left_comm (χ _) ((t:ℂ)*_),tsum_mul_left]
  rw [← hc.tsum_comm]
  simp_rw [tsum_mul_left]
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  field_simp

end RamifiedSiegelSeries.Elliptic

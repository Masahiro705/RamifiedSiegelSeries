module

public import RamifiedSiegelSeries.GlobalLevel

/-! # Poisson summation on a translated horizontal row -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex HurwitzZeta
open scoped UpperHalfPlane

variable (p : ℕ) [NeZero p] (z : ℍ) {t : ℝ}

def joinDigit (v : ZMod p × ℤ) : ℤ := p*v.2 + v.1.val

theorem joinDigit_cast (a : ZMod p) (d : ℤ) : (joinDigit p (a,d) : ZMod p) = a := by
  simp [joinDigit]

theorem joinDigit_bijective : Function.Bijective (joinDigit p) := by
  constructor
  · rintro ⟨a,d⟩ ⟨b,m⟩ he
    have h := congrArg (fun x : ℤ => (x : ZMod p)) he
    rw [joinDigit_cast,joinDigit_cast] at h
    subst b
    unfold joinDigit at he
    have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    have hd : d = m := mul_left_cancel₀ hp (add_right_cancel he)
    rw [hd]
  intro x
  have hd : (p:ℤ) ∣ x - (x : ZMod p).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨d,hd⟩ := hd
  exact ⟨(x,d),by simp only [joinDigit,← hd,sub_add_cancel]⟩

def phase (a : ZMod p) (k : ℤ) := cexp (2*π*I*a.val*k/p)

theorem phase_norm (a : ZMod p) (k : ℤ) : ‖phase p a k‖ = 1 := by
  rw [phase,norm_exp,← ofReal_natCast p,div_ofReal_re,← ofReal_natCast a.val,← ofReal_intCast k,mul_re,mul_re]
  simp

theorem shift_row (ht : 0 < t) (c : ℤ) (a : ZMod p) :
    (∑' d : ℤ, (gauss (dilate p z) (t/p) ![c,joinDigit p (a,d)] : ℂ)) =
    ((1 / (t/z.im)^(1/2:ℝ) : ℝ) : ℂ) * ∑' k, phase p a k * kernel z t c k := by
  have hy := z.im_pos
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let x : ℝ := (c:ℝ)*z.re + a.val/p
  have h := hasSum_int_evenKernel x (div_pos ht hy)
  have h' := hasSum_int_cosKernel x (one_div_pos.mpr (div_pos ht hy))
  have he (d : ℤ) : gauss (dilate p z) (t/p) ![c,joinDigit p (a,d)] =
      rexp (-π * (c:ℝ)^2 * (t*z.im)) * rexp (-π * (d+x)^2 * (t/z.im)) := by
    rw [gauss,height_row,← Real.exp_add]
    congr 1
    simp [x,joinDigit,dilate]
    field_simp
    ring
  have hφ (k : ℤ) : phase p a k * kernel z t c k =
      rexp (-π * (c:ℝ)^2 * (t*z.im)) *
        (cexp (2*π*I*x*k) * rexp (-π*(k:ℝ)^2*(1/(t/z.im)))) := by
    have hh : (2*π*I*x*k) = 2*π*I*a.val*k/p+2*π*I*((c:ℝ)*z.re:ℝ)*k := by
      unfold x
      push_cast
      ring
    rw [hh,Complex.exp_add,phase,kernel]
    ring
  simp only [hφ,tsum_mul_left,h'.tsum_eq]
  simp only [he,ofReal_mul,tsum_mul_left,
    (Complex.hasSum_ofReal.mpr h).tsum_eq,evenKernel_functional_equation]
  ring

end RamifiedSiegelSeries.Elliptic

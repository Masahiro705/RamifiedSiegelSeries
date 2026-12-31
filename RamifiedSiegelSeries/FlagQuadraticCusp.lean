module

public import RamifiedSiegelSeries.FlagQuadraticGaussLimit

/-!
# The cusp 2/p via the theta group

For p = 4k+1, three inversions separated by even translations send
2/p + i/(p² t) to 2k/p + it. Retaining the three square roots separately
determines the phase, which squaring the Gauss sum would lose.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.GaussLimit
open Real Complex Filter Topology

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

theorem translate (z : ℂ) : jacobiTheta (2*k+z) = jacobiTheta z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,show 2*((k:ℂ)+1)+z=2+(2*k+z) by ring,jacobiTheta_two_add,ih]

theorem invert {z : ℂ} (hz : z ≠ 0) :
    jacobiTheta (-1/z) = (-I*z)^(1/2:ℂ) * jacobiTheta z := by
  have hn : (-I*z)^(1/2:ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz))
  rw [jacobiTheta_eq_jacobiTheta₂,jacobiTheta_eq_jacobiTheta₂,
    jacobiTheta₂_functional_equation 0 z,zero_pow two_ne_zero,mul_zero,zero_div,
    Complex.exp_zero,mul_one,← mul_assoc,mul_one_div,div_self hn,one_mul]

def step (t : ℝ) := (2:ℂ)*k + -1 / tau p t

def finalPoint (t : ℝ) := (2:ℂ)*k/p + I*t

def factor (t : ℝ) :=
  (-I*tau p t)^(1/2:ℂ) * (-I*step p k t)^(1/2:ℂ) *
    ((t:ℂ)*(-I*(-1/finalPoint p k t)))^(1/2:ℂ)

omit [Fact p.Prime] in
theorem final_im (t : ℝ) : (finalPoint p k t).im = t := by
  rw [finalPoint,← ofReal_natCast p,← ofReal_natCast k,← ofReal_ofNat,← ofReal_mul,← ofReal_div,
    add_im,ofReal_im,zero_add,I_mul_im,ofReal_re]

theorem step_im {t : ℝ} (ht : 0 < t) : 0 < (step p k t).im := by
  rw [step,← ofReal_natCast k,← ofReal_ofNat,← ofReal_mul,add_im,ofReal_im,zero_add,
    neg_div,one_div,neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos (tau_im p ht) (Complex.normSq_pos.mpr
    (ne_of_apply_ne im (by rw [zero_im]; exact (tau_im p ht).ne')))

theorem step_eq (hk : p = 4*k+1) {t : ℝ} (ht : 0 < t) :
    -1/step p k t = 2 + -1/finalPoint p k t := by
  have a : tau p t ≠ 0 := ne_of_apply_ne im (by rw [zero_im]; exact (tau_im p ht).ne')
  have b : step p k t ≠ 0 := ne_of_apply_ne im (by rw [zero_im]; exact (step_im p k ht).ne')
  have c : finalPoint p k t ≠ 0 := ne_of_apply_ne im (by rw [zero_im,final_im]; exact ht.ne')
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have h : (p:ℂ) = 4*k+1 := by exact_mod_cast hk
  field_simp
  unfold step
  field_simp
  unfold finalPoint tau
  field_simp
  rw [h]
  ring_nf
  simp [I_sq]
  ring

theorem normalized (hk : p = 4*k+1) {t : ℝ} (ht : 0 < t) :
    factor p k t * (jacobiTheta (tau p t) / (t:ℂ)^(1/2:ℂ)) = jacobiTheta (finalPoint p k t) := by
  have a : tau p t ≠ 0 := ne_of_apply_ne im (by rw [zero_im]; exact (tau_im p ht).ne')
  have b : step p k t ≠ 0 := ne_of_apply_ne im (by rw [zero_im]; exact (step_im p k ht).ne')
  have c : finalPoint p k t ≠ 0 := ne_of_apply_ne im (by rw [zero_im,final_im]; exact ht.ne')
  have d : -1/finalPoint p k t ≠ 0 := div_ne_zero (by norm_num) c
  have ht' : (t:ℂ)^(1/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ht.ne'))
  have s₁ : jacobiTheta (step p k t) = (-I*tau p t)^(1/2:ℂ) * jacobiTheta (tau p t) := by
    rw [step,translate,invert a]
  have s₂ := invert b
  rw [step_eq p k hk ht,jacobiTheta_two_add,s₁] at s₂
  have s₃ := invert d
  rw [show -1/(-1/finalPoint p k t) = finalPoint p k t by field_simp] at s₃
  rw [s₃,s₂,factor,ofReal_mul_cpow ht.le]
  field_simp

omit [Fact p.Prime] in
theorem final_tends :
    Tendsto (fun t : ℝ => jacobiTheta (finalPoint p k t)) atTop (𝓝 1) := by
  have h : Tendsto (finalPoint p k) atTop (comap im atTop) :=
    tendsto_comap_iff.mpr (by simp only [Function.comp_def,final_im]; exact tendsto_id)
  apply tendsto_sub_nhds_zero_iff.mp
  refine (isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto h).trans_tendsto ?_
  simp only [Function.comp_def,final_im]
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
    (neg_lt_zero.mpr Real.pi_pos)).mpr tendsto_id)

end RamifiedSiegelSeries.Elliptic.GaussLimit

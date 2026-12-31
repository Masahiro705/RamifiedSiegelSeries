module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The two elliptic theta components

The components are the even and odd integer subseries in the
normalization exp(π i m² z / 2). All square roots use the principal
complex power.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open UpperHalfPlane Complex Filter
open scoped Manifold UpperHalfPlane Topology Real

def theta0 (z : ℍ) := jacobiTheta (2*(z:ℂ))

def theta1 (z : ℍ) := jacobiTheta ((z:ℂ)/2) - theta0 z

def thetaFactor (z : ℍ) := (-I * (z:ℂ) / 2) ^ (1 / 2 : ℂ)

private theorem twice_im (z : ℍ) : 0 < (2 * (z:ℂ)).im := by
  rw [two_mul,add_im]
  exact add_pos z.coe_im_pos z.coe_im_pos

private theorem half_im (z : ℍ) : 0 < ((z:ℂ)/2).im := by
  rw [div_ofNat_im]
  exact half_pos z.coe_im_pos

private theorem diff_twice (z : ℍ) :
    DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (2*w)) (z:ℂ) :=
  (differentiableAt_jacobiTheta (twice_im z)).comp (z:ℂ)
    (differentiableAt_id.const_mul (2:ℂ))

theorem mdifferentiable_theta0 : MDiff theta0 := fun z =>
  (diff_twice z).mdifferentiableAt.comp z z.mdifferentiable_coe

theorem mdifferentiable_theta1 : MDiff theta1 := by
  intro z
  have h : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (w / 2)) (z:ℂ) :=
    DifferentiableAt.comp (g := jacobiTheta) (f := fun w : ℂ => w / 2) (z:ℂ)
      (differentiableAt_jacobiTheta (half_im z))
      (DifferentiableAt.div_const (c := fun w : ℂ => w) differentiableAt_id (2:ℂ))
  exact (h.sub (diff_twice z)).mdifferentiableAt.comp z z.mdifferentiable_coe

private theorem theta_limit :
    Tendsto jacobiTheta (comap Complex.im atTop) (𝓝 1) :=
  tendsto_sub_nhds_zero_iff.mp
    (isBigO_at_im_infty_jacobiTheta_sub_one.trans_tendsto
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr Real.pi_pos) tendsto_comap)))

theorem tendsto_theta0 : Tendsto theta0 atImInfty (𝓝 1) := by
  apply theta_limit.comp (f := fun z : ℍ => 2*(z:ℂ))
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def,two_mul,add_im] using
    (Tendsto.const_mul_atTop (two_pos (α := ℝ))
      (show Tendsto (fun z : ℍ => (z:ℂ).im) atImInfty atTop from tendsto_comap))

theorem tendsto_theta1 : Tendsto theta1 atImInfty (𝓝 0) := by
  have h : Tendsto (fun z : ℍ => (z:ℂ)/2) atImInfty (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simp only [Function.comp_def,div_ofNat_im]
    simpa only [div_eq_mul_inv] using
      (Tendsto.atTop_mul_const (inv_pos.mpr (two_pos (α := ℝ)))
        (show Tendsto (fun z : ℍ => (z:ℂ).im) atImInfty atTop from tendsto_comap))
  have e := (theta_limit.comp h).sub tendsto_theta0
  rw [sub_self] at e
  exact e

def thetaTerm (z : ℍ) (m : ℤ) : ℂ := exp (π * I * (m:ℂ)^2 * (z:ℂ) / 2)

theorem hasSum_thetaTerm (z : ℍ) : HasSum (thetaTerm z) (jacobiTheta ((z:ℂ)/2)) := by
  have h := hasSum_jacobiTheta₂_term 0 (half_im z)
  simp only [jacobiTheta₂_term, mul_zero, zero_add, ← jacobiTheta_eq_jacobiTheta₂,
    ← mul_div_assoc] at h
  exact h

private def parity : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun m => 2*m) (fun m => 2*m+1)
  invFun := fun m => if m % 2 = 0 then Sum.inl (m/2) else Sum.inr (m/2)
  left_inv := by
    rintro (m|m)
    · change (if (2*m)%2 = 0 then Sum.inl (2*m/2) else Sum.inr (2*m/2)) =
        (Sum.inl m : ℤ ⊕ ℤ)
      rw [ite_eq_left (by omega),show 2*m/2 = m by omega]
    · change (if (2*m+1)%2 = 0 then Sum.inl ((2*m+1)/2) else Sum.inr ((2*m+1)/2)) =
        (Sum.inr m : ℤ ⊕ ℤ)
      rw [ite_eq_right (by omega),show (2*m+1)/2 = m by omega]
  right_inv := by
    intro m
    dsimp only
    split <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

theorem theta0_eq_tsum (z : ℍ) :
    theta0 z = ∑' m : ℤ, exp (π * I * (2*(m:ℂ))^2 * (z:ℂ) / 2) := by
  unfold theta0 jacobiTheta
  refine tsum_congr (fun m => congrArg Complex.exp ?_)
  ring

theorem theta1_eq_tsum (z : ℍ) :
    theta1 z = ∑' m : ℤ, exp (π * I * (2*(m:ℂ)+1)^2 * (z:ℂ) / 2) := by
  have h := (parity.hasSum_iff.mpr (hasSum_thetaTerm z)).summable
  have e := Summable.tsum_sum (h.comp_injective Sum.inl_injective)
    (h.comp_injective Sum.inr_injective)
  rw [(parity.hasSum_iff.mpr (hasSum_thetaTerm z)).tsum_eq] at e
  simp only [Function.comp_apply,parity,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,
    thetaTerm,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at e
  rw [theta1,theta0_eq_tsum,e,add_sub_cancel_left]

theorem theta0_T (z : ℍ) : theta0 (ModularGroup.T • z) = theta0 z := by
  rw [theta0,theta0,modular_T_smul,coe_vadd,ofReal_one,mul_add,mul_one,jacobiTheta_two_add]

theorem theta1_T (z : ℍ) : theta1 (ModularGroup.T • z) = I * theta1 z := by
  rw [theta1_eq_tsum,theta1_eq_tsum,modular_T_smul,coe_vadd,ofReal_one,← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have e : π * I * (2*(m:ℂ)+1)^2 * (1+(z:ℂ)) / 2 =
      (((m*m+m:ℤ):ℂ) * (2*π*I)) + π/2*I + π*I*(2*(m:ℂ)+1)^2*(z:ℂ)/2 := by
    push_cast
    ring
  rw [e,Complex.exp_add,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_div_two_mul_I,one_mul]

theorem theta0_S (z : ℍ) : theta0 (ModularGroup.S • z) =
    thetaFactor z * (theta0 z + theta1 z) := by
  let w : ℍ := ⟨(z:ℂ)/2,half_im z⟩
  have e : 2 * ((ModularGroup.S • z : ℍ) : ℂ) = ((ModularGroup.S • w : ℍ) : ℂ) := by
    rw [modular_S_smul,modular_S_smul]
    change 2 * (-(z:ℂ))⁻¹ = (-((z:ℂ)/2))⁻¹
    rw [inv_neg,inv_neg,inv_div,div_eq_mul_inv,mul_neg]
  rw [theta0,e,jacobiTheta_S_smul,theta1,add_sub_cancel,thetaFactor]
  change (-I * ((z:ℂ)/2)) ^ (1 / 2 : ℂ) * jacobiTheta ((z:ℂ)/2) = _
  rw [← mul_div_assoc]

theorem theta1_S (z : ℍ) : theta1 (ModularGroup.S • z) =
    thetaFactor z * (theta0 z - theta1 z) := by
  let w : ℍ := ⟨2*(z:ℂ),twice_im z⟩
  have e : ((ModularGroup.S • z : ℍ) : ℂ)/2 = ((ModularGroup.S • w : ℍ) : ℂ) := by
    rw [modular_S_smul,modular_S_smul]
    change (-(z:ℂ))⁻¹ / 2 = (-(2*(z:ℂ)))⁻¹
    rw [inv_neg,inv_neg,mul_inv,div_eq_mul_inv,neg_mul,mul_comm]
  have h : (-I * (w:ℂ)) ^ (1 / 2 : ℂ) = 2 * thetaFactor z := by
    have r : (4:ℂ) ^ (1 / 2 : ℂ) = 2 := by
      rw [show (4:ℂ) = (2:ℂ)^2 by norm_num,one_div,sq_cpow_two_inv (by norm_num)]
    rw [show -I * (w:ℂ) = 4*(-I*(z:ℂ)/2) by change -I * (2*(z:ℂ)) = _; ring,
      ofNat_mul_cpow,r]
    rfl
  rw [theta1,e,jacobiTheta_S_smul,h,theta0_S]
  change 2 * thetaFactor z * theta0 z - _ = _
  ring

end RamifiedSiegelSeries.Elliptic

module

public import RamifiedSiegelSeries.GlobalPoissonShift
public import RamifiedSiegelSeries.GlobalThetaPair
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Scalar theta series in arbitrary residue classes -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.Residue
open Complex UpperHalfPlane Finset Filter
open scoped Manifold Topology Real Classical

variable {M : ℕ} [NeZero M]

private theorem Mne : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)

private theorem Mpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)

def term (M : ℕ) (z : ℍ) (m : ℤ) : ℂ := exp (π*I*(m:ℂ)^2*(z:ℂ)/M)

def theta (z : ℍ) (a : ZMod M) : ℂ := ∑' n : ℤ, term M z (joinDigit M (a,n))

theorem im_div (z : ℍ) : 0 < ((z:ℂ)/M).im := by
  rw [div_natCast_im]
  exact div_pos z.coe_im_pos Mpos

theorem hasSum_term (z : ℍ) : HasSum (term M z) (jacobiTheta ((z:ℂ)/M)) := by
  have h := hasSum_jacobiTheta₂_term 0 (im_div (M := M) z)
  simp only [jacobiTheta₂_term, mul_zero, zero_add, ← jacobiTheta_eq_jacobiTheta₂,
    ← mul_div_assoc] at h
  exact h

theorem hasSum_theta (z : ℍ) (a : ZMod M) :
    HasSum (fun n : ℤ => term M z (joinDigit M (a,n))) (theta z a) := by
  exact ((hasSum_term z).summable.comp_injective (i := fun n => joinDigit M (a,n))
    ((joinDigit_bijective M).injective.comp (Prod.mk_right_injective a))).hasSum

theorem theta_eq (z : ℍ) (a : ZMod M) :
    theta z a = exp (π*I*(a.val:ℂ)^2*(z:ℂ)/M) * jacobiTheta₂ (a.val*(z:ℂ)) (M*(z:ℂ)) := by
  unfold theta jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [term,jacobiTheta₂_term,← exp_add]
  congr 1
  unfold joinDigit
  push_cast
  field_simp [Mne (M := M)]
  ring

theorem theta_diff (a : ZMod M) : MDiff (fun z : ℍ => theta z a) := by
  simp_rw [theta_eq]
  intro z
  have hm : 0 < ((M:ℂ)*(z:ℂ)).im := by
    simp only [mul_im,natCast_re,natCast_im,zero_mul,add_zero]
    exact mul_pos Mpos z.coe_im_pos
  have h : DifferentiableAt ℂ (fun w : ℂ => exp (π*I*(a.val:ℂ)^2*w/M) *
      jacobiTheta₂ (a.val*w) (M*w)) (z:ℂ) := by
    refine DifferentiableAt.mul (by fun_prop) ?_
    exact (hasFDerivAt_jacobiTheta₂ (a.val*(z:ℂ)) hm).differentiableAt.comp
      (f := fun w : ℂ => (a.val*w,M*w)) (z:ℂ) (by fun_prop)
  exact h.mdifferentiableAt.comp z z.mdifferentiable_coe

theorem theta_T (hM : Even M) (z : ℍ) (a : ZMod M) :
    theta (ModularGroup.T • z) a = exp (π*I*(a.val:ℂ)^2/M) * theta z a := by
  unfold theta
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [term,term,modular_T_smul,coe_vadd,ofReal_one,← exp_add]
  obtain ⟨m,hm⟩ := hM
  have hm' : (M : ℂ) = (m:ℂ)+m := by exact_mod_cast hm
  have h : π*I*(joinDigit M (a,n):ℂ)^2*(1+(z:ℂ))/M =
      ((m*n^2+a.val*n:ℤ):ℂ)*(2*π*I) +
      (π*I*(a.val:ℂ)^2/M + π*I*(joinDigit M (a,n):ℂ)^2*(z:ℂ)/M) := by
    unfold joinDigit
    push_cast
    field_simp [Mne (M := M)]
    rw [hm']
    ring
  rw [h,exp_add,exp_int_mul_two_pi_mul_I,one_mul]

def fourier (f : ZMod M → ℂ) (a : ZMod M) := ∑ b, ZMod.stdAddChar (a*b) * f b

theorem fourier_theta (z : ℍ) (a : ZMod M) :
    fourier (theta z) a = jacobiTheta₂ (a.val / (M:ℂ)) ((z:ℂ)/M) := by
  let e := Equiv.ofBijective _ (joinDigit_bijective M)
  have hs := (e.hasSum_iff.mpr (hasSum_jacobiTheta₂_term (a.val / (M:ℂ)) (im_div (M := M) z)))
  rw [← hs.tsum_eq,hs.summable.tsum_prod,tsum_fintype]
  refine sum_congr rfl fun b _ => ?_
  unfold theta
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hab : a*b = ((a.val*joinDigit M (b,n) : ℤ) : ZMod M) := by
    rw [Int.cast_mul,joinDigit_cast,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [hab,ZMod.stdAddChar_coe,term,← exp_add]
  change _ = jacobiTheta₂_term (joinDigit M (b,n)) _ _
  rw [jacobiTheta₂_term]
  congr 1
  push_cast
  ring

def factor (M : ℕ) (z : ℍ) := (-I * ((z:ℂ) / M)) ^ (1 / 2 : ℂ)

omit [NeZero M] in
theorem factor_sq (z : ℍ) : factor M z ^ 2 = -I * (z:ℂ) / M := by
  rw [factor,← Complex.cpow_mul_nat]
  norm_num
  ring

theorem theta_S (z : ℍ) (a : ZMod M) :
    theta (ModularGroup.S • z) a = factor M z * fourier (theta z) a := by
  have hn : factor M z ≠ 0 := by
    intro h
    have h' := factor_sq (M := M) z
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at h'
    exact (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero)
      Mne) h'.symm
  rw [fourier_theta,jacobiTheta₂_functional_equation,theta_eq,modular_S_smul]
  unfold factor at hn ⊢
  rw [← mul_assoc,← mul_assoc,mul_one_div_cancel hn,one_mul]
  change exp (π*I*(a.val:ℂ)^2*(-(z:ℂ))⁻¹/M) * jacobiTheta₂ (a.val*(-(z:ℂ))⁻¹)
    ((M:ℂ)*(-(z:ℂ))⁻¹) = _
  rw [← jacobiTheta₂_neg_left]
  congr 2 <;> field_simp [z.ne_zero,Mne (M := M)]

omit [NeZero M] in
theorem norm_term (z : ℍ) (m : ℤ) :
    ‖term M z m‖ = Real.exp (-(π*(m:ℝ)^2/M)*(z:ℂ).im) := by
  rw [term,norm_exp,div_natCast_re,← ofReal_intCast,← ofReal_pow]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,Complex.I_re,Complex.I_im]
  congr 1
  ring

theorem theta_limit (a : ZMod M) :
    Tendsto (fun z => theta z a) atImInfty (𝓝 (if a = 0 then 1 else 0)) := by
  let f (z : ℍ) (n : ℤ) := term M z (joinDigit M (a,n))
  let g (n : ℤ) : ℂ := if joinDigit M (a,n) = 0 then 1 else 0
  have eq₀ (n : ℤ) : joinDigit M (a,n) = 0 ↔ a = 0 ∧ n = 0 := by
    rw [← show joinDigit M (0,0) = 0 by simp [joinDigit],
        (joinDigit_bijective M).injective.eq_iff,Prod.mk.injEq,show joinDigit M (0,0) = 0 by simp [joinDigit]]
  have eg : ∑' n, g n = if a = 0 then 1 else 0 := by
    simp only [g,eq₀]
    by_cases ha : a = 0 <;> simp [ha]
  have hi : Tendsto (fun z : ℍ => (z:ℂ).im) atImInfty atTop := tendsto_comap
  rw [← eg]
  refine tendsto_tsum_of_dominated_convergence (f := f)
    (hasSum_theta (⟨I,by simp⟩ : ℍ) a).summable.norm ?_ ?_
  · intro n
    dsimp only [g,f]
    split_ifs with hn
    · simp [hn,term]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_term]
    apply Real.tendsto_exp_atBot.comp
    apply hi.const_mul_atTop_of_neg
    exact neg_lt_zero.mpr (div_pos (mul_pos Real.pi_pos
      (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn))) Mpos)
  · filter_upwards [hi.eventually (eventually_ge_atTop 1)] with z hz
    intro n
    dsimp only [f]
    rw [norm_term,norm_term,Real.exp_le_exp]
    apply mul_le_mul_of_nonpos_left (by simpa using hz)
    exact neg_nonpos.mpr (by positivity)

end RamifiedSiegelSeries.Elliptic.Residue

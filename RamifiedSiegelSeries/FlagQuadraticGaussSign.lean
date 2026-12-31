module

public import RamifiedSiegelSeries.FlagQuadraticCusp

/-! # Positive sign of the Gauss sum at primes congruent to one modulo four -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.GaussLimit
open Real Complex Filter Topology

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

private theorem inv_tendsto : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))

omit [Fact p.Prime] in
theorem tau_tends : Tendsto (tau p) atTop (𝓝 (2/(p:ℂ))) := by
  have h := (inv_tendsto.const_mul (I/(p:ℂ)^2)).const_add (2/(p:ℂ))
  rw [mul_zero,add_zero] at h
  exact h.congr' (Eventually.of_forall (fun t => by rw [tau,div_mul_eq_div_div,div_eq_mul_inv (I / _)]))

theorem step_tends (hk : p = 4*k + 1) : Tendsto (step p k) atTop (𝓝 (-1/2)) := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h := (tendsto_const_nhds.div (tau_tends p) (div_ne_zero (by norm_num) hp)
    (a := (-1:ℂ))).const_add (2*(k:ℂ))
  have e : (2:ℂ)*k + -1 / (2/(p:ℂ)) = -1/2 := by
    field_simp
    rw [show (p:ℂ) = 4*k+1 from by exact_mod_cast hk]
    ring
  rw [e] at h
  exact h

omit [Fact p.Prime] in
theorem last_tends : Tendsto (fun t : ℝ => (t:ℂ)*(-I*(-1/finalPoint p k t))) atTop (𝓝 1) := by
  have h := (inv_tendsto.const_mul (2*(k:ℂ)/p)).add_const I
  rw [mul_zero,zero_add] at h
  have h' := tendsto_const_nhds.div h I_ne_zero (a := I)
  rw [div_self I_ne_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  simp only [Pi.div_apply]
  rw [show (2:ℂ)*k/p*(t:ℂ)⁻¹ + I = finalPoint p k t / t from by
    unfold finalPoint; rw [add_div,mul_div_cancel_right₀ _ ht',div_eq_mul_inv (2*(k:ℂ)/p)]]
  rw [div_div_eq_mul_div]
  ring

theorem phases :
    (-I*(2/(p:ℂ)))^(1/2:ℂ) * (-I*(-1/2))^(1/2:ℂ) = ((p:ℂ)^(1/2:ℂ))⁻¹ := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hi : I.arg ≠ π := by rw [Complex.arg_I]; linarith [Real.pi_pos]
  have hn : I^(1/2:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl I_ne_zero)
  have e₁ : -I*(2/(p:ℂ)) = ((2/(p:ℝ):ℝ):ℂ)*(-I) := by push_cast; ring
  have e₂ : -I*(-1/2) = ((1/2:ℝ):ℂ)*I := by push_cast; ring
  rw [e₁,e₂,ofReal_mul_cpow (by positivity),ofReal_mul_cpow (by norm_num),
    ← inv_I,inv_cpow I _ hi,mul_mul_mul_comm,inv_mul_cancel₀ hn,mul_one,
    ← ofReal_mul_cpow (by positivity),← ofReal_mul,
    show (2/(p:ℝ))*(1/2) = (p:ℝ)⁻¹ by ring,ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hp.le,ofReal_natCast]

theorem factor_tends (hk : p = 4*k+1) :
    Tendsto (factor p k) atTop (𝓝 (((p:ℂ)^(1/2:ℂ))⁻¹)) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have a : -I * (2/(p:ℂ)) ∈ slitPlane := by
    rw [mem_slitPlane_iff,← ofReal_natCast p,← ofReal_ofNat,← ofReal_div,
      neg_mul,neg_im,I_mul_im,ofReal_re]
    exact .inr (neg_ne_zero.mpr (div_pos (by norm_num) hp).ne')
  have b : -I * (-1/2) ∈ slitPlane := by
    rw [mem_slitPlane_iff,neg_mul,neg_im,I_mul_im]
    norm_num
  have h₁ := ((tau_tends p).const_mul (-I)).cpow
    (tendsto_const_nhds (x := (1/2:ℂ))) a
  have h₂ := ((step_tends p k hk).const_mul (-I)).cpow
    (tendsto_const_nhds (x := (1/2:ℂ))) b
  have h₃ := (last_tends p k).cpow (tendsto_const_nhds (x := (1/2:ℂ))) one_mem_slitPlane
  have h := (h₁.mul h₂).mul h₃
  rw [one_cpow,mul_one,phases] at h
  exact h

theorem gauss_positive (h2 : p ≠ 2) (hk : p = 4*k+1) :
    gaussFactor p = (p:ℂ)^(1/2:ℂ) := by
  have h := (factor_tends p k hk).mul (gauss_limit p h2)
  have he := tendsto_nhds_unique (h.congr' ((eventually_gt_atTop 0).mono
    (fun _ ht => normalized p k hk ht))) (final_tends p k)
  have hn : (p:ℂ)^(1/2:ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  have h' := congrArg ((p:ℂ)^(1/2:ℂ) * ·) he
  rwa [mul_inv_cancel_left₀ hn,mul_one] at h'

end RamifiedSiegelSeries.Elliptic.GaussLimit

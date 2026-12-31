module

public import RamifiedSiegelSeries.IntegralComparison

/-! # Nonvanishing of the spectral denominators in the absolute half-plane

For `u = q^(2s)` the factors excluded by regularity involve powers of
modulus greater than one. The powers in the column denominators have
modulus less than one, including in the final column. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset

variable {m n : ℕ} {s : ℂ}

private theorem spectral_norm (hm : 1 < m) (s : ℂ) :
    ‖(((m:ℂ)^(-s))^2)⁻¹‖ = (m:ℝ)^(s.re + s.re) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h : ‖(m:ℂ)^(-s)‖ = (m:ℝ)^(-s.re) := by
    rw [← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
  rw [norm_inv, norm_pow, h, Real.rpow_neg hp.le, inv_pow, inv_inv, sq, Real.rpow_add hp]

private theorem spectral_bound (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    (n:ℝ) - 1 < s.re + s.re := by
  have hn : (n:ℝ) ≤ (n:ℝ)*n := by
    exact_mod_cast (show n ≤ n*n by nlinarith)
  linarith

theorem spectral_regular {m n : ℕ} (hm : 1 < m) {s : ℂ}
    (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    Full.Regular (m : ℝ) ((((m:ℂ)^(-s))^2)⁻¹*(m:ℂ)/(m:ℂ)^n) n := by
  have hq : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp := zero_lt_one.trans hq
  rw [Complex.ofReal_natCast]
  intro k _
  have h : 1 < ‖(m:ℂ) * ((((m:ℂ)^(-s))^2)⁻¹ * (m:ℂ)/(m:ℂ)^n) * ((m:ℂ)^2)^k‖ := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, spectral_norm hm, norm_pow, ← pow_mul,
        norm_pow, Complex.norm_natCast, ← Real.rpow_add_one hp.ne',
        ← Real.rpow_sub_natCast hp.ne', mul_comm (m:ℝ), ← Real.rpow_add_one hp.ne',
        ← Real.rpow_add_natCast hp.ne']
    exact Real.one_lt_rpow hq (by linarith [spectral_bound hs, Nat.cast_nonneg (α := ℝ) (2*k)])
  exact sub_ne_zero.mpr fun he => h.ne (by rw [← he, norm_one])

theorem spectral_denominator {m n : ℕ} (hm : 1 < m) {s : ℂ}
    (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) (j : Fin (n+1)) :
    cPoch ((m:ℂ)^2) (m/((m:ℂ)^n*(((m:ℂ)^(-s))^2)⁻¹)) j.val ≠ 0 := by
  have hq : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp := zero_lt_one.trans hq
  refine prod_ne_zero_iff.mpr fun k hk => ?_
  have hk' : (k:ℝ)+1 ≤ (n:ℝ) := by
    exact_mod_cast (show k+1 ≤ n by have := mem_range.mp hk; omega)
  have h : ‖(m:ℂ)/((m:ℂ)^n*(((m:ℂ)^(-s))^2)⁻¹) * ((m:ℂ)^2)^k‖ < 1 := by
    rw [norm_mul, norm_div, norm_mul, spectral_norm hm, norm_pow, ← pow_mul,
        norm_pow, Complex.norm_natCast, mul_comm ((m:ℝ)^n), ← Real.rpow_add_natCast hp.ne']
    conv_lhs => lhs; lhs; rw [← Real.rpow_one (m:ℝ)]
    rw [← Real.rpow_sub hp, ← Real.rpow_add_natCast hp.ne']
    apply Real.rpow_lt_one_of_one_lt_of_neg hq
    push_cast
    linarith [spectral_bound hs]
  exact sub_ne_zero.mpr fun he => h.ne (by rw [← he, norm_one])

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.FourierCovariance
public import RamifiedSiegelSeries.FourierExpansionModel
public import RamifiedSiegelSeries.SectionGauss
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # Evaluation of the Weil phase in the standard odd split space -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Finset Local Module
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ψ : AddChar K ℂ}

omit [Fintype K] [DecidableEq K] in
private theorem primitive_field (hψ : ψ ≠ 0) : Primitive ψ := by
  intro x hx
  by_contra! ha
  apply hψ
  apply AddChar.ext
  intro t
  simpa [div_mul_cancel₀ _ hx] using ha (t/x)

private theorem square_sum (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) :
    (∑ x : K, ψ (x^2)) = ∑ y : K, (quadraticChar K y : ℂ) * ψ y := by
  have hF : ringChar K ≠ 2 := by
    intro he
    exact h2 (by simpa [he] using (ringChar.Nat.cast_ringChar (R := K)))
  rw [← sum_fiberwise univ (fun x : K => x^2) (fun x => ψ (x^2))]
  trans ∑ y : K, ((quadraticChar K y : ℂ)+1) * ψ y
  · refine sum_congr rfl fun y _ => ?_
    have hc : ((univ.filter fun x : K => x^2 = y).card : ℂ) = (quadraticChar K y : ℂ)+1 := by
      have h := quadraticChar_card_sqrts hF y
      rw [show {x : K | x^2 = y}.toFinset = univ.filter (fun x => x^2 = y) by ext; simp] at h
      exact_mod_cast h
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg ψ (mem_filter.mp hx).2
  simp only [add_mul,one_mul,sum_add_distrib,AddChar.sum_eq_zero_iff_ne_zero.mpr hψ,add_zero]

/-- The hyperbolic pairs each contribute the field cardinal to the Gauss sum. -/
theorem weilGamma_standard (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (m : ℕ) :
    weilGamma (standardB K m) ψ =
      (Real.sqrt (Fintype.card K) : ℂ)⁻¹ * ∑ z : K, ψ (z^2) := by
  have hh (x : Fin m → K) :
      (∑ y : Fin m → K, ψ (2 * (x ⬝ᵥ y))) =
        if x = 0 then (Fintype.card K : ℂ)^m else 0 := by
    simpa only [dotProduct_smul, smul_eq_mul, dotProduct_comm _ x,
      smul_eq_zero, h2, false_or] using dot_orthogonality (primitive_field hψ) ((2:K) • x)
  have hs : (∑ v : Standard K m, ψ (standardB K m v v / 2)) =
      (Fintype.card K : ℂ)^m * ∑ z : K, ψ (z^2) := by
    simp only [standard_diagonal, mul_div_cancel_left₀ _ h2, Standard, Fintype.sum_prod_type,
      standardQ, AddChar.map_add_eq_mul, ← sum_mul, hh, ← mul_sum]
    simp
  rw [weilGamma, hs, (standard_split h2 m).dim, pow_succ, pow_mul, inv_pow,
    ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast, inv_pow]
  have hn : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- The phase has square equal to the quadratic character of −1. -/
theorem weilGamma_sq (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (m : ℕ) :
    weilGamma (standardB K m) ψ ^ 2 = (quadraticChar K (-1) : ℂ) := by
  have hF : ringChar K ≠ 2 := by
    intro he
    exact h2 (by simpa [he] using (ringChar.Nat.cast_ringChar (R := K)))
  have hg := quadratic_gauss_square (primitive_field hψ) (fun y hy => isUnit_iff_ne_zero.mpr hy)
    1 isUnit_one (fun y => (quadraticChar K y : ℂ)) (by simp)
    (by exact_mod_cast quadraticChar_sum_zero hF) (fun x y => by rw [map_mul, Int.cast_mul])
    (fun y hy => by exact_mod_cast quadraticChar_sq_one hy)
  simp only [one_mul, Nat.card_eq_fintype_card] at hg
  rw [weilGamma_standard h2 hψ, mul_pow, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity), Complex.ofReal_natCast, square_sum h2 hψ, hg,
    mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]

end RamifiedSiegelSeries.FiniteFourier

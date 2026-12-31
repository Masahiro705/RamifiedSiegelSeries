module

public import RamifiedSiegelSeries.FrickeGerm

/-! # Nonzero spectral factors on punctured neighborhoods

All shifted factorials are nonzero as meromorphic germs. This also
establishes generic invertibility without assigning a value at a pole.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial Filter
open scoped Topology

variable {O : Type*} [CommRing O] {π : O} [Finite (Level π 1)]

theorem cPoch_spectralU_ne (hm : 1 < Nat.card (Level π 1)) (s a b : ℂ) (j : ℕ) :
    ∀ᶠ t in 𝓝[≠] s, cPoch b (a / spectralU π t) j ≠ 0 := by
  let D : ℂ[X] := ∏ k ∈ Finset.range j, (1 - C a * X^2 * C (b^k))
  have hd : D ≠ 0 := by
    intro he
    have e := congrArg (eval (0:ℂ)) he
    simp [D,eval_prod] at e
  filter_upwards [polynomial_ne_zero_punctured hm hd s] with t ht
  unfold D at ht
  rw [eval_prod] at ht
  simpa only [cPoch, Normalization.poch, spectralU, spectralVar,div_inv_eq_mul,
    eval_sub,eval_one,eval_mul,eval_pow,eval_X,eval_C] using ht

theorem lambdaZero_spectralU_ne (hm : 1 < Nat.card (Level π 1)) (q : ℝ) (n : ℕ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, fullLambdaZero q (spectralU π t) n ≠ 0 := by
  unfold fullLambdaZero
  by_cases h : n%2 = 0
  · simp only [h,ite_true,cLambdaZero,Normalization.lambdaZero]
    filter_upwards [cPoch_spectralU_ne hm s (1/q) (Normalization.base q) (n/2),
      cPoch_spectralU_ne hm s 1 ((q:ℂ)^2) (n/2)] with t h₁ h₂
    rw [mul_comm (spectralU π t),← div_div]
    exact div_ne_zero h₁ h₂
  · simp only [h,ite_false,oddLambdaZero]
    filter_upwards [cPoch_spectralU_ne hm s (((q:ℂ)^2)⁻¹) (((q:ℂ)^2)⁻¹) (n/2),
      cPoch_spectralU_ne hm s q ((q:ℂ)^2) (n/2)] with t h₁ h₂
    exact div_ne_zero h₁ h₂

theorem ratio_spectralU_ne (hm : 1 < Nat.card (Level π 1)) (q : ℝ) (n : ℕ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, ∀ j : Fin (n+1),
      cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*spectralU π t)) j.val ≠ 0 ∧
      fullRatio q (spectralU π t) n j.val ≠ 0 := by
  refine eventually_all.mpr fun j => ?_
  have h (s : ℂ) := cPoch_spectralU_ne hm s (q/(q:ℂ)^n) ((q:ℂ)^2) j.val
  filter_upwards [h s,(tendsto_neg_punctured s).eventually (h (-s))] with t ht ht'
  rw [div_div] at ht
  change cPoch _ (_ / spectralU π (-t)) _ ≠ 0 at ht'
  rw [spectralU_neg,div_inv_eq_mul,div_mul_eq_mul_div,mul_comm (q:ℂ)] at ht'
  exact ⟨ht,div_ne_zero (mul_ne_zero
    (pow_ne_zero _ (one_div_ne_zero (spectralU_ne_zero π t))) ht') ht⟩

end RamifiedSiegelSeries.Local

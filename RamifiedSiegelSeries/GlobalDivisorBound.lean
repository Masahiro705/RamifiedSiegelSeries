module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # An elementary subpower bound for the divisor count -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Finset Filter

private theorem rpow_factorization {n : ℕ} (hn : n ≠ 0) (e : ℝ) :
    (n:ℝ)^e = ∏ p ∈ n.primeFactors, ((p:ℝ)^e)^(n.factorization p) := by
  have h (s : Finset ℕ) :
      (↑(∏ p ∈ s, p^(n.factorization p)):ℝ)^e =
        ∏ p ∈ s, ((p:ℝ)^e)^(n.factorization p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [prod_insert hp,prod_insert hp,Nat.cast_mul,Real.mul_rpow (by positivity)
        (by positivity),ih,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
        mul_comm _ e,Real.rpow_mul_natCast (by positivity)]
  have hh := h n.primeFactors
  rwa [← Nat.prod_primeFactors_pow_factorization hn] at hh

private theorem prime_power_bound {x c : ℝ} (hx : 1 < x) (hc : 1 ≤ c)
    (hd : 1 ≤ c*(x-1)) (k : ℕ) :
    (k:ℝ) + 1 ≤ c * x^k := by
  have h := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) k
  rw [add_sub_cancel] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ c))
  nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) k)]

theorem divisor_bound {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ K * (n:ℝ)^e := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ)))
  let d := (2:ℝ)^e-1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) he)
  let C := max 1 d⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  let f : ℕ → ℝ := fun p => if p < N then C else 1
  have hf (p : ℕ) : 1 ≤ f p := by unfold f; split <;> first | exact hC | exact le_rfl
  refine ⟨C^N,one_le_pow₀ hC,fun n hn => ?_⟩
  have hprod : ∏ p ∈ n.primeFactors, f p ≤ C^N := by
    have hh : ∏ p ∈ n.primeFactors, f p = ∏ _p ∈ n.primeFactors.filter (· < N), C :=
      (Finset.prod_filter _ _).symm
    rw [hh,prod_const]
    apply pow_le_pow_right₀ hC
    simpa using card_le_card (show n.primeFactors.filter (· < N) ⊆ range N from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,rpow_factorization hn.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hprod
    (prod_nonneg fun p _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _))
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hx := Real.one_lt_rpow (show 1 < (p:ℝ) by linarith) he
  rw [Nat.cast_add,Nat.cast_one]
  refine prime_power_bound hx (hf p) ?_ _
  unfold f
  split
  next h =>
    have hle : d ≤ (p:ℝ)^e-1 :=
      sub_le_sub_right (Real.rpow_le_rpow (by norm_num) hp2 he.le) 1
    nth_rw 1 [← inv_mul_cancel₀ hd.ne']
    exact mul_le_mul (le_max_right 1 d⁻¹) hle hd.le (by linarith)
  next h =>
    have hb : 2 ≤ (p:ℝ)^e := hN p (not_lt.mp h)
    linarith

end RamifiedSiegelSeries.Spherical

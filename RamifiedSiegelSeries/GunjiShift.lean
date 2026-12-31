module

public import RamifiedSiegelSeries.GunjiGamma

/-! # Completion factors under the degree-lowering shift -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji

/-- Lowering the channel index while shifting σ to σ−1 leaves only
two endpoint factors. No division by β is needed. -/
theorem gamma_shift {q X : ℂ} (hq : q ≠ 0) (β : ℂ) (i : ℕ)
    (h : ∀ k : ℕ, k ≤ 2*i+3 → X^2 ≠ q^k) :
    gamma q X β (i+1) * (X^2 - q^(i+2)) =
      β * (X^2-q^2) * gamma q (X/q) β i := by
  induction i with
  | zero => simp [gamma]
  | succ i ih =>
    have h' : ∀ k : ℕ, k ≤ 2*i+1 → (X/q)^2 ≠ q^k := by
      intro k hk he
      rw [div_pow, div_eq_iff (pow_ne_zero _ hq), ← pow_add] at he
      exact h (k+2) (by omega) he
    have step (k : ℕ) : (X/q)^2 - q^k = (X^2-q^(k+2))/q^2 := by
      rw [div_pow, pow_add, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
    rw [gamma_succ β (i := i+1) (fun k hk => h k (by omega)),gamma_succ β h',
      step, step, div_div_div_cancel_right₀ (pow_ne_zero _ hq),
      show 2*i+1+2 = 2*(i+1)+1 by omega]
    calc
      _ = β * ((X^2 - q^(i+1+2))/(X^2 - q^(2*(i+1)+1))) *
          (gamma q X β (i+1) * (X^2-q^(i+2))) := by
            simp only [div_eq_mul_inv]
            ac_rfl
      _ = _ := by rw [ih (fun k hk => h k (by omega))]; ac_rfl

end RamifiedSiegelSeries.Gunji

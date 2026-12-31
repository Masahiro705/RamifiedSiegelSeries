module

public import RamifiedSiegelSeries.RawMatrix
import Mathlib.Tactic.LinearCombination

/-!
# The adjacent-column equation for the full eigenvalues

Clearing the two shifted factorials leaves a linear equation without
division by a spectral value. Reversing the indices gives the same
equation, since the two geometric factors multiply to the square of q^n.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji

variable {q : ℝ} {n j : ℕ} {u : ℂ}

theorem eval_step (hq : 1 < q) (hu : u ≠ 0) (hj : j < n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0) :
    ((q:ℂ)^n*u - q*((q:ℂ)^j)^2) * fullEval q u n (j+1) =
    ((q:ℂ)^n - u*q*((q:ℂ)^j)^2) * fullEval q u n j := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have h0 : cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j ≠ 0 := hden ⟨j,by omega⟩
  have h1 : cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) (j+1) ≠ 0 := hden ⟨j+1,by omega⟩
  rw [fullEval_poch hq hu hj h1,fullEval_poch hq hu hj.le h0]
  simp only [fullRatio,← mul_div_assoc]
  rw [div_eq_div_iff h1 h0]
  simp only [cPoch,Normalization.poch_succ,pow_succ]
  field_simp
  ring

theorem eval_reverse (hq : 1 < q) (hu : u ≠ 0) (hj : j < n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0) :
    ((q:ℂ)^n*u - q*((q:ℂ)^(n-(j+1)))^2) * fullEval q u n j =
    ((q:ℂ)^n - u*q*((q:ℂ)^(n-(j+1)))^2) * fullEval q u n (j+1) := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hm : ((q:ℂ)*((q:ℂ)^(n-(j+1)))^2) * (q*((q:ℂ)^j)^2) = ((q:ℂ)^n)^2 := by
    rw [mul_mul_mul_comm,← sq,← mul_pow,← mul_pow,← pow_add,
      show n-(j+1)+j = n-1 by omega,← pow_succ',Nat.sub_add_cancel (by omega)]
  apply mul_left_cancel₀ (pow_ne_zero n hq0)
  linear_combination ((q:ℂ)*((q:ℂ)^(n-(j+1)))^2) * eval_step hq hu hj hden -
    (u * fullEval q u n j - fullEval q u n (j+1)) * hm

end RamifiedSiegelSeries.Gunji

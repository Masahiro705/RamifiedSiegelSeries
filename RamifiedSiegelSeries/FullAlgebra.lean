module

public import Mathlib.Tactic.LinearCombination
public import RamifiedSiegelSeries.FullSeries

/-! # Two contiguous relations with a common telescoping term -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Full

set_option maxHeartbeats 2000000 in
theorem combine {q Q x y t z A B C D F G : ℂ}
    (hq : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (h₁ : 1-q^2*y ≠ 0) (h₂ : 1-q*x*y*z ≠ 0)
    (hB : (1-q^2*y*z)*B = (1-q^2*y)*(1-Q*z)*A)
    (hC : (1-q*x*y*z)*C = (1-Q*z)*(1-q*t*x*y)*A)
    (hD : (1-q*x*y*z)*(x-1)*D = -(1-x*z)*(1-q*t*x*y)*A)
    (hF : z*(1-q*x*y*z)*F = (1-t*Q^2*z)*(1-z/t)*(1-x*z)*A)
    (hG : z*(1-q^2*y)*G = (1-q*Q*z)*(1-z)*B) :
    ((x-1)/t*(1-t*Q)*D + (Q-x)*(1-t*Q)*A - ((Q/(q*y)-1)*B + (Q-Q/(q*y))*C) = F-G) ∧
    ((q*y-1)*C + (Q-q*y)*t*B - ((Q/x-1)*(1-t*Q)*A + (Q-Q/x)*(1-t*Q)*D) =
      -(q*t*y)*(F-G)) := by
  constructor
  · apply mul_left_cancel₀ h₂
    linear_combination (norm := (field_simp; ring))
      ((q*y-Q*z)*(1-q*x*y*z)/(q*y*z*(1-q^2*y)))*hB -
      (Q-Q/(q*y))*hC + ((1-t*Q)/t)*hD - (1/z)*hF + ((1-q*x*y*z)/(z*(1-q^2*y)))*hG
  · apply mul_left_cancel₀ h₂
    linear_combination (norm := (field_simp; ring))
      (-(q*y-Q*z)*t*(1-q*x*y*z)/(z*(1-q^2*y)))*hB +
      (q*y-1)*hC - (Q/x*(1-t*Q))*hD + (q*t*y/z)*hF -
      (q*t*y*(1-q*x*y*z)/(z*(1-q^2*y)))*hG

end RamifiedSiegelSeries.Full

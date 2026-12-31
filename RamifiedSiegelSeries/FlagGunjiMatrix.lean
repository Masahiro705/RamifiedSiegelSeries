module

public import RamifiedSiegelSeries.GunjiUpReflection
import Mathlib.Tactic.LinearCombination

/-!
# The two even flag combinations and Gunji's quadratic eigenbasis

In degree two the combinations from the two involutions give the
completed reversal in the U(p)-eigenbasis. The argument is valid
over complex parameters off the singular loci of the change of basis.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open Matrix Finset Gunji

variable {p X Y ε : ℂ}

private theorem coeff02 (hp : Gunji.Good p) :
    Gunji.b p X 1 0 2 = -p * (p-1) / (X^2-p^3) := by
  rw [b_product X 1 hp.1 (show 0+2*1=2 by decide),prod_two]
  norm_num [denom]
  have h := sub_ne_zero.mpr (hp.2 2 (by decide))
  rw [← mul_assoc,← neg_mul,mul_div_mul_right _ _ h]

theorem completed_zero (hp : Gunji.Good p) (v : Fin 3 → ℂ) :
    Gunji.completed p X 1 ε v 0 = v 0 + (-p * (p-1) / (X^2-p^3)) * v 2 := by
  norm_num [Gunji.completed,gamma,mulVec,dotProduct,Fin.sum_univ_succ,B,tri,coeff02 hp]
  simp [b]

theorem completed_one (v : Fin 3 → ℂ) :
    Gunji.completed p X 1 ε v 1 = ε * v 1 := by
  norm_num [Gunji.completed,gamma,mulVec,dotProduct,Fin.sum_univ_succ,B,tri,b]

theorem completed_two (he : ε^2 = 1/p) (v : Fin 3 → ℂ) :
    Gunji.completed p X 1 ε v 2 = (1/p) * ((X^2-p^2) / (X^2-p^3)) * v 2 := by
  norm_num [Gunji.completed,gamma,mulVec,dotProduct,Fin.sum_univ_succ,B,tri,b,he]

private theorem zero_scaled (hp : Gunji.Good p) (hxy : X*Y = p^3)
    (hg : Gunji.Regular p X 2) (v : Fin 3 → ℂ) :
    p^2 * (X-Y) * Gunji.completed p X 1 ε v 0 =
      p^2 * (X-Y) * v 0 - (p-1) * Y * v 2 := by
  rw [completed_zero hp]
  have hn := sub_ne_zero.mpr (hg 3 (by decide) (by decide))
  field_simp
  linear_combination (p-1) * X * v 2 * hxy

private theorem two_scaled (hp : Gunji.Good p) (hxy : X*Y = p^3)
    (hg : Gunji.Regular p X 2) (he : ε^2 = 1/p) (v : Fin 3 → ℂ) :
    p^2 * (X-Y) * Gunji.completed p X 1 ε v 2 = (p*X-Y) * v 2 := by
  rw [completed_two he]
  have hn := sub_ne_zero.mpr (hg 3 (by decide) (by decide))
  have hp' := hp.1
  field_simp
  linear_combination (1-p) * X * v 2 * hxy

/-- The flag equations give Gunji's reversal of all three completed eigensections. -/
theorem gunji_reversal (hp : Gunji.Good p) (hx : X ≠ 0) (hy : Y = p^3/X)
    (hg : Gunji.Regular p X 2) (he : ε^2 = 1/p) (v w : Fin 3 → ℂ)
    (h1 : w 1 = v 1)
    (hplus : w 2 + p * w 0 = v 2 + p * v 0)
    (hminus : (X - p*Y) * (w 2 - p^2 * w 0) = (Y - p*X) * (v 2 - p^2 * v 0)) :
    ∀ i : Fin (2+1), Gunji.completed p Y 1 ε w i = Gunji.completed p X 1 ε v i.rev := by
  have hyx : Y * X = p^3 := (eq_div_iff hx).mp hy
  have hxy : X * Y = p^3 := (mul_comm _ _).trans hyx
  have hg' := hg.reflect hp.1 hx hy
  have hn : Y - X ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hg 3 (by decide) (by decide) (by rw [sq,← hxy,h]))
  have hp' : 1+p ≠ 0 := by
    intro h
    exact hp.2 2 (by decide) (by linear_combination (p-1)*h)
  have hs := mul_ne_zero (pow_ne_zero 2 hp.1) hn
  intro i
  fin_cases i
  · change Gunji.completed p Y 1 ε w 0 = Gunji.completed p X 1 ε v 2
    apply mul_left_cancel₀ hs
    rw [zero_scaled hp hyx hg',show Y-X = -(X-Y) by ring,mul_neg,neg_mul,
      neg_mul,two_scaled hp hxy hg he]
    apply mul_left_cancel₀ hp'
    linear_combination p * (Y-p*X) * hplus + hminus
  · change Gunji.completed p Y 1 ε w 1 = Gunji.completed p X 1 ε v 1
    rw [completed_one,completed_one,h1]
  · change Gunji.completed p Y 1 ε w 2 = Gunji.completed p X 1 ε v 0
    apply mul_left_cancel₀ hs
    rw [two_scaled hp hyx hg' he,show Y-X = -(X-Y) by ring,mul_neg,neg_mul,zero_scaled hp hxy hg]
    apply mul_left_cancel₀ hp'
    linear_combination p * (p*Y-X) * hplus - hminus

end RamifiedSiegelSeries.Spherical.QuadraticTwo

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Finite Fourier transform of the Legendre character

The additive character has positive phase. The formula includes
frequencies divisible by p and negative integer frequencies.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex
open scoped Real

variable (p : ℕ) [Fact p.Prime]

def legendre (x : ZMod p) : ℂ := (quadraticChar (ZMod p) x : ℤ)

def legendreChar : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem legendreChar_apply (x : ZMod p) : legendreChar p x = legendre p x := rfl

theorem legendreChar_ne_one (h2 : p ≠ 2) : legendreChar p ≠ 1 := by
  apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
  exact quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])

theorem legendreChar_quadratic : (legendreChar p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)

@[simp] theorem legendre_zero : legendre p 0 = 0 := by simp [legendre]
@[simp] theorem legendre_one : legendre p 1 = 1 := by simp [legendre]

theorem legendre_mul (a b : ZMod p) :
    legendre p (a*b) = legendre p a * legendre p b := map_mul (legendreChar p) _ _

theorem legendre_sum (h2 : p ≠ 2) : ∑ a : ZMod p, legendre p a = 0 :=
  MulChar.sum_eq_zero_of_ne_one (legendreChar_ne_one p h2)

/-- Gauss sum of the Legendre character, with positive phase 2πi/p. -/
def gaussFactor : ℂ := gaussSum (legendreChar p) ZMod.stdAddChar

theorem gaussFactor_sq (h2 : p ≠ 2) :
    gaussFactor p ^ 2 = legendre p (-1) * p := by
  rw [gaussFactor,gaussSum_sq (legendreChar_ne_one p h2) (legendreChar_quadratic p)
    (ZMod.isPrimitive_stdAddChar p),ZMod.card,legendreChar_apply]

theorem gaussFactor_ne_zero (h2 : p ≠ 2) : gaussFactor p ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (legendreChar_ne_one p h2) (ZMod.isPrimitive_stdAddChar p)

theorem legendre_dft (h2 : p ≠ 2) (b : ZMod p) :
    (∑ a : ZMod p, legendre p a * ZMod.stdAddChar (b*a)) =
      legendre p b * gaussFactor p := by
  by_cases hb : b = 0
  · simp [hb,legendre_sum p h2]
  obtain ⟨u,rfl⟩ := isUnit_iff_ne_zero.mpr hb
  have h := gaussSum_mulShift_eq (legendreChar p) ZMod.stdAddChar u
  rw [(legendreChar_quadratic p).inv] at h
  exact h

theorem stdAddChar_mul_int (a : ZMod p) (k : ℤ) :
    ZMod.stdAddChar ((k:ZMod p)*a) = exp (2*π*I*a.val*k/p) := by
  have he : (k:ZMod p)*a = ((a.val*k : ℤ) : ZMod p) := by simp [mul_comm]
  rw [he,ZMod.stdAddChar_coe]
  push_cast
  ring_nf

theorem legendre_gauss (h2 : p ≠ 2) (k : ℤ) :
    (∑ a : ZMod p, legendre p a * exp (2*π*I*a.val*k/p)) =
      legendre p k * gaussFactor p := by
  simp_rw [← stdAddChar_mul_int]
  exact legendre_dft p h2 k

theorem gaussFactor_eq (h2 : p ≠ 2) :
    gaussFactor p = ∑ a : ZMod p, legendre p a * exp (2*π*I*a.val/p) := by
  simpa using (legendre_gauss p h2 1).symm

end RamifiedSiegelSeries.Elliptic

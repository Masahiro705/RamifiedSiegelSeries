module

public import RamifiedSiegelSeries.RawEdge

/-!
# Transport of the asymmetric prefactor to all rows

For the first row of each parity block use `Raw.edge`. Increasing the
half-index `I` changes both formulas by the same factor. The two apparent
poles introduced by shifting the products are controlled by `Full.Regular`
and the separation of even and odd powers of `q`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

namespace Raw

open Full

variable {q : ℝ} {u : ℂ} {N e d I J R : ℕ}

private theorem cancel {f h : ℂ} (hf : f ≠ 0) (hh : h ≠ 0)
    (hf' : 1-f ≠ 0) (hh' : 1-h ≠ 0) :
    (1-h⁻¹)/(1-f⁻¹) * ((1-f)/(1-h)) = f/h := by
  rw [show 1-h⁻¹ = -(1-h)/h by field_simp; ring, show 1-f⁻¹ = -(1-f)/f by field_simp; ring]
  field_simp

private theorem transport {f h z : ℂ} (hf : f ≠ 0) (hh : h ≠ 0)
    (hf' : 1-f ≠ 0) (hh' : 1-h ≠ 0) (A E D F H : ℂ) :
    A * (E*(1-h⁻¹)/(D*(1-f⁻¹))) *
        (((1-f)/(1-f*z)*F)/((1-h)/(1-h*z)*H)) =
      A * (E/D) * (F/H) * (f/h * ((1-h*z)/(1-f*z))) := by
  rw [← cancel hf hh hf' hh']
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private theorem shift {s t B : ℂ} (hs : t * B = s) (hz : 1 - t * B ^ J ≠ 0) :
    cPoch B t J = (1 - t) / (1 - t * B ^ J) * cPoch B s J := by
  rw [div_mul_eq_mul_div, eq_div_iff hz, mul_comm, tshift, hs]

private theorem jump (hq : 1 < q) (hu : u ≠ 0) (hi : I < N) (hj : J + R = N)
    (hr : Regular q (u*q/(q : ℂ)^(2*N+e+d)) (2*N+e+d)) :
    let t := u*q/(q : ℂ)^(2*N+e+d)
    rawPrefactor q u N e d (I+1) J =
      rawPrefactor q u N e d I J * (t * ((1-q*g q (I+R+e))/(1-q*t*g q (I+R+e)))) := by
  let t := u*q/(q : ℂ)^(2*N+e+d)
  let f := u * (q : ℂ)^e / (q : ℂ)^d * g q (I+1)
  let h := (q : ℂ)^(2*N)*(q : ℂ)^(2*e)/q * g q (I+1)
  have hq0 := nz hq
  have hf : f ≠ 0 := mul_ne_zero
    (div_ne_zero (mul_ne_zero hu (pow_ne_zero _ hq0)) (pow_ne_zero _ hq0)) (gn hq _)
  have hh : h ≠ 0 := mul_ne_zero
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)) hq0) (gn hq _)
  have ht : t = f/h := by
    unfold t f h
    rw [pow_add, pow_add _ (2*N), show 2*e = e+e by omega, pow_add _ e]
    have := gn hq (I+1)
    field_simp
  have hh' : h = q * g q (I+N+e) := by
    unfold h
    rw [gm, gm, show 2*(I+N+e)=2*N+2*e+2*I by omega, pow_add, pow_add, Nat.mul_succ, pow_add]
    field_simp
  have hf' : f = q * t * g q (I+N+e) := by
    rw [show q * t * g q (I+N+e) = q * g q (I+N+e) * t by ring, ← hh', ht,
      mul_div_cancel₀ _ hh]
  have hJ : g (q : ℂ) (I+N+e) * b q ^ J = g q (I+R+e) := by
    rw [bg, ← div_eq_mul_inv, div_eq_iff (gn hq J), g, g, g, ← pow_add,
      show I + R + e + J = I + N + e by omega]
  have hhz : h * b q ^ J = q * g q (I+R+e) := by rw [hh', mul_assoc, hJ]
  have hfz : f * b q ^ J = q * t * g q (I+R+e) := by rw [hf', mul_assoc, hJ]
  have hn (s : ℕ) : 1-q*g q s ≠ 0 := by
    rw [gm, ← pow_succ']
    exact sub_ne_zero.mpr (by simpa using gap hq (show 0 ≠ 2*s+1 by omega))
  have h₁ : 1-f ≠ 0 := by rw [hf']; exact hr _ (by omega)
  have h₂ : 1-h ≠ 0 := by rw [hh']; exact hn _
  have hz₁ : 1-f*b q^J ≠ 0 := by rw [hfz]; exact hr _ (by omega)
  have hz₂ : 1-h*b q^J ≠ 0 := by rw [hhz]; exact hn _
  have hgb : g q (I+1) * b q = g q I := by
    rw [g, g, b, pow_succ, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hq0), mul_one]
  have hf₀ : f * b q = u * (q : ℂ)^e / (q : ℂ)^d * g q I := by
    unfold f
    rw [mul_assoc, hgb]
  have hh₀ : h * b q = (q : ℂ)^(2*N)*(q : ℂ)^(2*e)/q * g q I := by
    unfold h
    rw [mul_assoc, hgb]
  have hf₁ : b q * (q : ℂ)^d / (u*(q : ℂ)^e) * b q ^ I = f⁻¹ := by
    rw [bg]
    unfold f g b
    rw [pow_succ _ I]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hh₁ : 1/((q : ℂ)^(2*N)*(q : ℂ)^(1+2*e)) * b q ^ I = h⁻¹ := by
    rw [bg, hh', g, g, pow_add, pow_add, pow_add, pow_one, pow_mul _ 2 N, pow_mul _ 2 e]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  dsimp only
  unfold t at ht
  rw [← hhz, ← hfz, ht]
  unfold rawPrefactor
  dsimp only
  erw [ps, ps, hh₁, hf₁, shift hf₀ hz₁, shift hh₀ hz₂]
  exact transport (z := b q ^ J) hf hh h₁ h₂ _ _ _ _ _

end Raw

/-- Equality of the two prefactors, for all four admissible parity choices.
The row and column are `2*I+e` and `2*J+d`, respectively. -/
theorem rawPrefactor_eq {q : ℝ} {u : ℂ} {N e d I J R : ℕ}
    (hq : 1 < q) (hu : u ≠ 0) (he : e ≤ 1) (hd : d ≤ 1)
    (hi : I ≤ N) (hj : J + R = N)
    (hr : Full.Regular q (u*q/(q : ℂ)^(2*N+e+d)) (2*N+e+d)) :
    let n := 2*N+e+d
    let t := u*q/(q : ℂ)^n
    rawPrefactor q u N e d I J =
      revWeight q n (2*R+e) * t^I * ((1-t*(q : ℂ)^n)/(1-(q : ℂ)^n))^e *
        headFactor q t (I+R+e) := by
  dsimp only
  induction I with
  | zero => simpa only [pow_zero, mul_one, Nat.zero_add] using Raw.edge hq hu he hd hj hr
  | succ I ih =>
    have hstep (t : ℂ) (s : ℕ) : headFactor q t (s+1) =
        headFactor q t s * ((1-q*Full.g q s)/(1-q*t*Full.g q s)) := by
      rw [headFactor, headFactor, Full.ps, Full.ps, div_mul_div_comm]
      rfl
    have hs := Raw.jump hq hu (show I < N by omega) hj hr
    dsimp only at hs
    rw [hs, ih (by omega), show I+1+R+e = I+R+e+1 by omega, hstep, pow_succ _ I]
    ring

end RamifiedSiegelSeries

module

public import RamifiedSiegelSeries.TrivialSpectralShift

/-!
# The tridiagonal operator in the mixed-parity eigenbasis

Shifting degree and uncentered exponent changes the spectral parameter
from X to X/q. The mixed-parity transformation converts the three
neighboring standard coefficients to a single shifted coordinate.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji.Trivial
open Matrix Finset

variable {q X : ℂ} {i j : ℕ}

theorem mix_shift (hq : q ≠ 0) (X : ℂ) (i j : ℕ) :
    q^i*(q^(j+1)-1)*(if i=0 then 0 else mix q (X/q) (i-1) j) =
      q^(j+1)*(q^i-1)*mix q X i (j+1) := by
  cases i with
  | zero => simp
  | succ i =>
    have h₁ := factor_shift hq X i j
    have h₂ : q^i * off q (X/q) i j =
        q^j * (q^(i+1)-1) * factor q X (i+1) j / q := by
      cases j with
      | zero =>
        simp [off,factor,b]
      | succ j =>
        rw [off,Nat.add_sub_cancel,pow_succ q j]
        field_simp
        linear_combination factor_shift hq X i j
    rw [ite_eq_right (by omega),Nat.add_sub_cancel,mix,mix,
      show X/q-q^(i+1) = (X-q^(i+1+1))/q by rw [pow_succ q (i+1)];field_simp,
      inv_div,show q / (X-q^(i+1+1)) = q*(X-q^(i+1+1))⁻¹ by rw [div_eq_mul_inv],
      show off q X (i+1) (j+1) = factor q X (i+1) j * (q^(j+1)-1) by simp [off],
      pow_succ q (j+1),pow_succ q j,pow_succ q i]
    rw [pow_succ q j,pow_succ q i] at h₁
    rw [pow_succ q i] at h₂
    linear_combination (norm := (field_simp;ring))
      q^2*(X-q^i*q*q)⁻¹*(X/q-q^j*q)*h₁ -
      q^2*(X-q^i*q*q)⁻¹*(q^j*q-1)*h₂

private theorem scalar_step (q X I J u v b c : ℂ)
    (hv : I*v + b*(X^2-I*J*q)*(J-I) = 0)
    (hu : I*(J*q-1)*u+c*(X^2-I*(J*q)*q)*(J*q-I) = 0) :
    I*(J*q-1)*((X^2-J*q*q)*(c*(X-J*q*q)-b*(J*q-1)) +
      (q-1)*(X+J*q)*(b*(X-J*q)-u) + q*(u*(X-J)-v)) =
    (X^2-I*q)*(J*q)*(I-1)*(c*(X-J*q*q)-b*(J*q-1)) := by
  linear_combination -q*(J*q-1)*hv + (X-J*q*q)*hu

theorem mix_step (hq : Good q)
    (hx : X^2 ≠ q^(i+j+1)) (hx' : X^2 ≠ q^(i+(j+1)+1)) :
    (X^2-q^(j+2))*mix q X i (j+1) + (q-1)*(X+q^(j+1))*mix q X i j +
        q*(q^j-1)*mix q X i (j-1) =
      (X^2-q^(i+1))*(if i=0 then 0 else mix q (X/q) (i-1) j) := by
  have hv := factor_previous hq hx
  have hu := factor_previous hq hx'
  rw [mul_assoc (q^i) (q^j-1)] at hv
  rw [Nat.add_sub_cancel,pow_succ q j] at hu
  have h := scalar_step q X (q^i) (q^j) _ _ _ _ hv hu
  have hh : (q^j-1) * mix q X i (j-1) =
      (X-q^(i+1))⁻¹ * (off q X i j * (X-q^j) - (q^j-1)*off q X i (j-1)) := by
    cases j with
    | zero => simp [off]
    | succ j =>
      rw [mix,Nat.add_sub_cancel,show off q X i (j+1) = factor q X i j * (q^(j+1)-1) by simp [off]]
      ring
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hq.1) (sub_ne_zero.mpr (hq.2 (j+1) (by omega))))
  rw [mul_left_comm _ (X^2-_),mix_shift hq.1,mul_assoc q (q^j-1),hh,mix,mix,
    show off q X i (j+1) = factor q X i j * (q^(j+1)-1) by simp [off],
    pow_succ q (j+1),pow_succ q j,pow_succ q i]
  linear_combination (X-q^i*q)⁻¹ * h

end RamifiedSiegelSeries.Gunji.Trivial

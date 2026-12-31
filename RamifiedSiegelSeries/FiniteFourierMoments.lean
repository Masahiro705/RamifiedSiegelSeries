module

public import RamifiedSiegelSeries.FiniteFourierRecursion
public import Mathlib.Tactic.FieldSimp

/-!
# Fourier moments of isotropic frames

A two-parameter weight on the pairing rank and intersection dimension
turns the three possible frame extensions into a nearest-neighbour
recursion. At parameter zero it gives the normalized Fourier transform
of the surjections.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset
open scoped Classical

def factors (Q x : ℂ) (a : ℕ) : ℂ := ∏ b ∈ range a, (1 - x / Q ^ b)

def momentWeight (Q : ℂ) (n i a k t : ℕ) : ℂ :=
  factors Q (Q ^ n * Q ^ t / Q ^ i) a / factors Q (Q ^ n) (k+a)

def moment (Q : ℂ) (m n i j a : ℕ) : ℂ :=
  frameSum Q m i j (momentWeight Q n i a)

variable {Q : ℂ} {m n i j k t a : ℕ}

private theorem factors_succ (Q x : ℂ) (a : ℕ) :
    factors Q x (a+1) = factors Q x a * (1 - x / Q ^ a) := prod_range_succ _ _

private theorem factors_shift (hQ : Q ≠ 0) (x : ℂ) (a : ℕ) :
    factors Q (x*Q) (a+1) = factors Q x a * (1-x*Q) := by
  unfold factors
  rw [prod_range_succ', pow_zero, div_one]
  simp_rw [pow_succ, mul_div_mul_right _ _ hQ]

theorem factors_ne (hQ : 1 < ‖Q‖) (h : k ≤ n) : factors Q (Q ^ n) k ≠ 0 := by
  have hq : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hQ)
  refine prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr fun he => ?_
  have hp : Q ^ n = Q ^ b := by
    simpa using (div_eq_iff (pow_ne_zero b hq)).mp he.symm
  have hn := congrArg norm hp
  rw [norm_pow, norm_pow] at hn
  exact (pow_lt_pow_right₀ hQ ((mem_range.mp hb).trans_le h)).ne hn.symm

private theorem moment_right (hQ : 1 < ‖Q‖) (hn : k+a < n) (i j t : ℕ)
    (D : ℂ) (hD : D * Q^k * Q^t = Q^i * Q^j) :
    D * (momentWeight Q n i a (k+1) t - momentWeight Q n i (a+1) k t) =
      Q^j * (momentWeight Q n i a (k+1) t - momentWeight Q n i a k t) := by
  have hq : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hQ)
  have hd := factors_ne hQ (show k+a+1 ≤ n from hn)
  have he := factors_ne hQ hn.le
  apply mul_right_cancel₀ hd
  rw [mul_assoc, sub_mul, mul_assoc, sub_mul]
  unfold momentWeight
  rw [show k+1+a=k+a+1 by omega, ← Nat.add_assoc k a 1,
    div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd, factors_succ Q (Q^n) (k+a),
    ← mul_assoc (_ / _), div_mul_cancel₀ _ he,
    factors_succ Q (Q^n * Q^t / Q^i), pow_add]
  field_simp
  linear_combination (factors Q (Q^n * Q^t / Q^i) a * Q^n) * hD

private theorem moment_left (hQ : 1 < ‖Q‖) (hn : k+a < n) (i j t : ℕ)
    (D : ℂ) (hD : D * Q^k * Q^t = Q^i * Q^j) :
    (D-Q^j) * (momentWeight Q n i a k (t+1) - momentWeight Q n i a k t) =
      Q^j * (1-Q^a) * (momentWeight Q n i a k t - momentWeight Q n i (a-1) k t) := by
  cases a with
  | zero => simp [momentWeight, factors]
  | succ a =>
    have hq : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hQ)
    have hd := factors_ne hQ (show k+a+1 ≤ n by omega)
    have he := factors_ne hQ (show k+a ≤ n by omega)
    apply mul_right_cancel₀ hd
    rw [mul_assoc, sub_mul _ _ (factors _ _ _), mul_assoc (Q^j * _), sub_mul _ _ (factors _ _ _)]
    unfold momentWeight
    rw [Nat.succ_sub_one, ← Nat.add_assoc k a 1, div_mul_cancel₀ _ hd,
      div_mul_cancel₀ _ hd, factors_succ Q (Q^n) (k+a),
      ← mul_assoc (_ / _), div_mul_cancel₀ _ he,
      show Q^n * Q^(t+1) / Q^i = Q^n * Q^t / Q^i * Q by rw [pow_succ]; ring,
      factors_shift hq, factors_succ Q (Q^n * Q^t / Q^i), pow_add Q k a, pow_succ Q a]
    field_simp
    linear_combination (factors Q (Q^n * Q^t / Q^i) a * Q^n * (1-Q^a*Q)) * hD

private theorem moment_step_aux (J D M A u v w p z : ℂ) (hJ : J ≠ 0) (hD : D ≠ 0)
    (hr : D * (v-p) = J * (v-u)) (hl : (D-J)*(w-u) = J*(1-A)*(u-z)) :
    M/J * v + M/D * (u-v) + D * (w-u) - J * w =
      M/J * p - J*A*u + J*(A-1)*z := by
  field_simp
  linear_combination M * hr + (J*D) * hl

theorem moment_step (hQ : 1 < ‖Q‖) (hn : k+a < n) (h1 : k+t ≤ i+j)
    (hd : i+j-k-t ≤ m) (hj : j ≤ m) :
    step Q m i j (momentWeight Q n i a) k t =
      Q^(2*m) / Q^j * momentWeight Q n i (a+1) k t -
      Q^j * Q^a * momentWeight Q n i a k t +
      Q^j * (Q^a-1) * momentWeight Q n i (a-1) k t := by
  have hq : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hQ)
  have hD : Q^(i+j-k-t)*Q^k*Q^t = Q^i*Q^j := by
    rw [← pow_add, ← pow_add, ← pow_add, show i+j-k-t+k+t = i+j by omega]
  dsimp only [step]
  rw [pow_sub₀ _ hq (by omega : j ≤ 2*m), pow_sub₀ _ hq (by omega : i+j-k-t ≤ 2*m), ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact moment_step_aux _ _ _ _ _ _ _ _ _ (pow_ne_zero _ hq) (pow_ne_zero _ hq)
    (moment_right hQ hn i j t _ hD) (moment_left hQ hn i j t _ hD)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype K]
    {B : V →ₗ[K] V →ₗ[K] K} {X : Submodule K V}
local notation "q" => (Fintype.card K : ℂ)

theorem moment_succ (h : SplitOdd B m) (hx : X ∈ planes B i) (ha : j + a < n) :
    moment q m n i (j+1) a =
      q^(2*m)/q^j * moment q m n i j (a+1) -
      q^j * q^a * moment q m n i j a +
      q^j * (q^a-1) * moment q m n i j (a-1) := by
  have hQ : 1 < ‖q‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast (Fintype.one_lt_card (α := K))
  have hs (f : ℕ → ℕ → ℂ) : frameSum q m i j f =
      ∑ Z ∈ stratum B j j, pairWeight B X (columns K Z) f := by
    rw [frameSum_eq h (mem_planes.mp hx).2, (mem_planes.mp hx).1]
  unfold moment
  rw [frameSum]
  simp only [hs, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun Z hz => ?_
  have hy : columns K Z ∈ planes B j := (mem_filter.mp hz).2
  obtain ⟨hk,ht,hu⟩ := pairing_bounds h hx hy
  have hj := isotropic_bound h (mem_planes.mp hy).2
  rw [(mem_planes.mp hy).1] at hj
  unfold pairWeight
  exact moment_step hQ (by omega) (by omega) (by omega) hj

theorem moment_vanish (h : SplitOdd B m) (hx : X ∈ planes B i) (hj : m < j) (n a : ℕ) :
    moment q m n i j a = 0 := by
  rw [moment, ← (mem_planes.mp hx).1, ← frameSum_eq h (mem_planes.mp hx).2]
  refine sum_eq_zero fun Z hz => False.elim ?_
  have hd := isotropic_bound h (mem_stratum.mp hz).2
  rw [(mem_stratum.mp hz).1] at hd
  omega

end RamifiedSiegelSeries.FiniteFourier

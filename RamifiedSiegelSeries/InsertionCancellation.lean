module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Coefficients of paired factors (§2.11 and §10 of the insertion note)

For the isolated polynomial once adjacent terms have been paired, shifting
the variable by q cancels the interior factors. The resulting two-step
coefficient relation avoids any division by a potentially zero coefficient.
The variable and the common linear scale are allowed to be complex.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Cancellation
open Polynomial Finset

variable {q : ℝ} {b u : ℂ} {k n : ℕ}

theorem coeff_rescale (P : ℂ[X]) (u : ℂ) (k : ℕ) :
    (P.comp (C u * X)).coeff k = P.coeff k * u ^ k := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [add_comp, coeff_add, hP, hQ, coeff_add, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
      ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

theorem coeff_rescale_zero (P : ℂ[X]) (hu : u ≠ 0) (k : ℕ) :
    (P.comp (C u * X)).coeff k = 0 ↔ P.coeff k = 0 := by
  rw [coeff_rescale, mul_eq_zero, or_iff_left (pow_ne_zero k hu)]

def pairs (q b : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ j ∈ range n, (1 - C (b * q^(2*j)) * X^2)

def lin (u : ℂ) : ℂ[X] := 1 + C u * X

theorem shift (q b : ℂ) (n : ℕ) :
    (pairs q b n).comp (C q * X) * (1 - C b * X^2) =
    pairs q b n * (1 - C (b * q^(2*n)) * X^2) := by
  have hs (j : ℕ) :
      (1 - C (b * q^(2*j)) * X^2).comp (C q * X) =
      1 - C (b * q^(2*(j+1))) * X^2 := by
    rw [sub_comp, one_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← map_pow, ← mul_assoc, ← map_mul, mul_assoc, ← pow_add, Nat.mul_succ]
  unfold pairs
  rw [Polynomial.prod_comp, ← prod_range_succ]
  simp_rw [hs]
  rw [prod_range_succ']
  simp

private theorem quad_coeff (P : ℂ[X]) (a : ℂ) (k : ℕ) :
    (P * (1 - C a * X^2)).coeff (k+2) =
      P.coeff (k+2) - P.coeff k * a := by
  rw [mul_sub, mul_one, coeff_sub, ← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

/-- Division-free version of the adjacent elementary symmetric ratio. -/
theorem pairs_rec (q b : ℂ) (n k : ℕ) :
    (q^(k+2)-1) * (pairs q b n).coeff (k+2) =
      b * (q^k - q^(2*n)) * (pairs q b n).coeff k := by
  have h := congrArg (fun P : ℂ[X] ↦ P.coeff (k+2)) (shift q b n)
  simp only [quad_coeff, coeff_rescale] at h
  linear_combination h

@[simp] theorem pairs_zero (q b : ℂ) (n : ℕ) : (pairs q b n).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [pairs, eval_prod]

private theorem powers (hq : 1 < q) {a b : ℕ} :
    (q:ℂ)^a = (q:ℂ)^b ↔ a = b := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj]
  exact (pow_right_strictMono₀ hq).injective.eq_iff

theorem gap (hq : 1 < q) (hk : 0 < k) : (q:ℂ)^k - 1 ≠ 0 := by
  rw [sub_ne_zero, ← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
  exact (one_lt_pow₀ hq hk.ne').ne'

theorem pairs_odd (q b : ℂ) (n k : ℕ) :
    (pairs q b n).coeff (2*k+1) = 0 := by
  induction n generalizing k with
  | zero => simp [pairs, Polynomial.coeff_one]
  | succ n ih =>
    rw [pairs, prod_range_succ, mul_sub, mul_one, coeff_sub, ← mul_assoc, coeff_mul_X_pow',
      coeff_mul_C]
    rw [← pairs]
    cases k with
    | zero => rw [ih 0, ite_eq_right (by omega), sub_zero]
    | succ k =>
      rw [ih, ite_eq_left (by omega), show 2*(k+1)+1-2 = 2*k+1 by omega, ih]
      ring

theorem pairs_even (hq : 1 < q) (hb : b ≠ 0) (hk : k ≤ n) :
    (pairs q b n).coeff (2*k) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := sub_ne_zero.mpr (mt (powers hq).mp (show 2*k ≠ 2*n by omega))
    rw [Nat.mul_succ]
    exact right_ne_zero_of_mul (show ((q:ℂ)^(2*k+2)-1) * (pairs q b n).coeff (2*k+2) ≠ 0 by
      rw [pairs_rec]
      exact mul_ne_zero (mul_ne_zero hb hd) (ih (by omega)))

theorem pairs_iff (hq : 1 < q) (hb : b ≠ 0) (hk : k ≤ 2*n) :
    (pairs q b n).coeff k = 0 ↔ k % 2 = 1 := by
  rcases Nat.even_or_odd k with ⟨j, hj⟩|⟨j, hj⟩
  · rw [show k = 2*j by omega]
    exact iff_of_false (pairs_even hq hb (by omega)) (by omega)
  · rw [hj, pairs_odd]
    exact iff_of_true rfl (by omega)

theorem lin_coeff (P : ℂ[X]) (u : ℂ) (k : ℕ) :
    (P * lin u).coeff (k+1) = P.coeff (k+1) + P.coeff k * u := by
  rw [lin, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C]

@[simp] theorem lin_zero (P : ℂ[X]) (u : ℂ) :
    (P * lin u).coeff 0 = P.coeff 0 := by
  rw [lin, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X_zero, add_zero]

/-- One leftover linear factor makes every coefficient in range nonzero. -/
theorem one_end (hq : 1 < q) (hb : b ≠ 0) (hu : u ≠ 0) (hk : k ≤ 2*n+1) :
    (pairs q b n * lin u).coeff k ≠ 0 := by
  cases k with
  | zero => rw [lin_zero, pairs_zero]; exact one_ne_zero
  | succ k =>
    rw [lin_coeff]
    by_cases he : k % 2 = 1
    · rw [(pairs_iff hq hb (by omega)).mpr he, zero_mul, add_zero]
      exact mt (pairs_iff hq hb (by omega)).mp (by omega)
    · rw [show k+1 = 2*(k/2)+1 by omega, pairs_odd, zero_add]
      exact mul_ne_zero (mt (pairs_iff hq hb (by omega)).mp he) hu


/-- The factors left by pairing the indices 2,3 through 2D−2,2D−1. -/
def twoEnds (q ρ : ℂ) (D : ℕ) : ℂ[X] :=
  pairs q (q^2) (D-1) * lin 1 * lin (ρ * q^D)

private theorem pair_lin_even (q b u : ℂ) (n k : ℕ) :
    (pairs q b n * lin u).coeff (2*k) = (pairs q b n).coeff (2*k) := by
  cases k with
  | zero => rw [lin_zero]
  | succ k => rw [Nat.mul_succ, lin_coeff, pairs_odd, zero_mul, add_zero]

variable {ρ : ℂ} {D : ℕ}

theorem twoEnds_odd (q ρ : ℂ) (D j : ℕ) :
    (twoEnds q ρ D).coeff (2*j+1) =
    (1 + ρ * q^D) * (pairs q (q^2) (D-1)).coeff (2*j) := by
  rw [twoEnds, lin_coeff, lin_coeff, pair_lin_even, pairs_odd]
  ring

theorem twoEnds_even (q ρ : ℂ) (D j : ℕ) (hD : 0 < D) :
    (q^(2*j+2)-1) * (twoEnds q ρ D).coeff (2*j+2) =
    (q^(2*j+2) - (q^D)^2 + ρ*q^D*(q^(2*j+2)-1)) *
      (pairs q (q^2) (D-1)).coeff (2*j) := by
  rw [twoEnds, lin_coeff, lin_coeff, lin_coeff, pairs_odd, zero_mul, add_zero, mul_add, pairs_rec]
  have he : q^2 * q^(2*(D-1)) = (q^D)^2 := by
    rw [← pow_add, ← pow_mul, show 2+2*(D-1) = D*2 by omega]
  linear_combination -(pairs q (q^2) (D-1)).coeff (2*j) * he

private theorem plus_ne (hq : 1 < q) (m n : ℕ) : (q:ℂ)^m + (q:ℂ)^n ≠ 0 := by
  have h := zero_lt_one.trans hq
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  exact (add_pos (pow_pos h _) (pow_pos h _)).ne'

private theorem square_ne (hq : 1 < q) : (q:ℂ)^2 ≠ 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_ne_zero]
  exact pow_ne_zero _ (zero_lt_one.trans hq).ne'

theorem sign (hρ : ρ^2 = 1) : ρ = 1 ∨ ρ = -1 := by
  have he : (ρ-1)*(ρ+1) = 0 := by linear_combination hρ
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

private theorem odd_ne (hq : 1 < q) (hD : 0 < D) (hρ : ρ^2 = 1) (j : ℕ)
    (hj : 2*j+1 ≤ 2*D) : (twoEnds q ρ D).coeff (2*j+1) ≠ 0 := by
  rw [twoEnds_odd]
  refine mul_ne_zero ?_ (pairs_even hq (square_ne hq) (by omega))
  rcases sign hρ with rfl|rfl
  · simpa using plus_ne hq 0 D
  · simpa [sub_eq_add_neg] using (neg_ne_zero.mpr (gap hq hD))

private theorem even_zero (hq : 1 < q) (hD : 0 < D) (hρ : ρ^2 = 1) (j : ℕ)
    (hj : 2*j+2 ≤ 2*D) :
    (twoEnds q ρ D).coeff (2*j+2) = 0 ↔ ρ = 1 ∧ 2*j+2 = D := by
  have hp : (pairs q ((q:ℂ)^2) (D-1)).coeff (2*j) ≠ 0 :=
    pairs_even hq (square_ne hq) (by omega)
  have hg := gap hq (show 0 < 2*j+2 by omega)
  rw [← mul_right_inj' hg, mul_zero, twoEnds_even _ _ _ _ hD, mul_eq_zero, or_iff_left hp]
  rcases sign hρ with rfl|rfl
  · rw [show (q:ℂ)^(2*j+2) - ((q:ℂ)^D)^2 + 1*(q:ℂ)^D*((q:ℂ)^(2*j+2)-1) =
        ((q:ℂ)^D+1)*((q:ℂ)^(2*j+2)-(q:ℂ)^D) by ring,
      mul_eq_zero, or_iff_right (by simpa using plus_ne hq D 0), sub_eq_zero,
      powers hq, and_iff_right rfl]
  · rw [show (q:ℂ)^(2*j+2) - ((q:ℂ)^D)^2 + -1*(q:ℂ)^D*((q:ℂ)^(2*j+2)-1) =
        -((q:ℂ)^D-1)*((q:ℂ)^(2*j+2)+(q:ℂ)^D) by ring]
    exact iff_of_false (mul_ne_zero (neg_ne_zero.mpr (gap hq hD)) (plus_ne hq _ _))
      (fun h ↦ (by norm_num : (-1:ℂ) ≠ 1) h.1)

/-- Complete cancellation test for the two unpaired linear factors. -/
theorem two_ends (hq : 1 < q) (hD : 0 < D) (hρ : ρ^2 = 1) (hk : k ≤ 2*D) :
    (twoEnds q ρ D).coeff k = 0 ↔ ρ = 1 ∧ k = D ∧ D % 2 = 0 := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · cases j with
    | zero =>
      rw [show k = 0 by omega, twoEnds, lin_zero, lin_zero, pairs_zero]
      exact iff_of_false one_ne_zero (fun h ↦ hD.ne h.2.1)
    | succ j =>
      rw [show k = 2*j+2 by omega, even_zero hq hD hρ j (by omega)]
      exact ⟨fun h ↦ ⟨h.1,h.2,by omega⟩, fun h ↦ ⟨h.1,h.2.1⟩⟩
  · rw [hj]
    exact iff_of_false (odd_ne hq hD hρ j (by omega)) (fun h ↦ by omega)

end RamifiedSiegelSeries.Insertion.Cancellation

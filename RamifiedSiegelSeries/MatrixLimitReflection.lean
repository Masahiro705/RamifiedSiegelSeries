module

public import RamifiedSiegelSeries.SeriesPolynomialAnalytic
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Clearing denominators in a reflected row equation

Writing X = q^(-s), a reflected series is polynomial in 1/X.
A single power of X clears all these denominators. The resulting
row equation is an identity of polynomials when it holds in a right
half-plane. Its last column computes the numerator of the scalar.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial

theorem eval_reflect_mul {x : ℂ} (hx : x ≠ 0) {d : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ d) :
    (reflect d P).eval x = x^d * P.eval x⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero hx)
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) x⁻¹ d P hd
  rw [invOf_eq_inv, inv_inv, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx),
    mul_comm] at he
  exact he

theorem polynomial_eq_of_halfplane {q : ℕ} (hq : 1 < q) (n : ℕ) {P Q : ℂ[X]}
    (H : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      P.eval ((q:ℂ)^(-s)) = Q.eval ((q:ℂ)^(-s))) : P = Q := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a := (n : ℝ)*(n+1)/2
  have hinj : Function.Injective (fun k : ℕ => (q:ℂ)^(-((a:ℂ)+k))) := by
    intro k l he
    simp only [Complex.cpow_neg, inv_inj, Complex.cpow_add _ _ hn,
      Complex.cpow_natCast] at he
    have h := mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (.inl hn)) he
    refine (show StrictMono (fun i : ℕ => (q:ℝ)^i) from fun _ _ hi =>
      pow_lt_pow_right₀ hq' hi).injective ?_
    apply Complex.ofReal_injective
    simpa using h
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k,rfl⟩
  apply H
  rw [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
  exact lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg k))
    (lt_add_of_pos_right _ (by positivity))

variable {n d q : ℕ}

/-- The last column determines the numerator of the local coefficient. -/
def reflectedRow (d : ℕ) (S : Fin (n+1) → ℂ[X])
    (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]) (j : Fin (n+1)) : ℂ[X] :=
  ∑ i, P i j * reflect d (S i)

theorem reflectedRow_eval {x : ℂ} (hx : x ≠ 0)
    {S : Fin (n+1) → ℂ[X]} (hd : ∀ i, (S i).natDegree ≤ d)
    (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]) (j : Fin (n+1)) :
    (reflectedRow d S P j).eval x = x^d * ∑ i, (P i j).eval x * (S i).eval x⁻¹ := by
  rw [reflectedRow, eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_mul, eval_reflect_mul hx (hd i), mul_left_comm]

end RamifiedSiegelSeries.Local

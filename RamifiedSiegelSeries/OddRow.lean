module

public import RamifiedSiegelSeries.OddRowShift
public import RamifiedSiegelSeries.OddProduct
public import RamifiedSiegelSeries.ComplexKernel

/-!
# First-row evaluation in degree `2N+1`

The weighted first row and the signed spectral product obey the same
translation by `q²`. At `u = q` only the first term remains. Interpolating
at the odd powers of `q` avoids every singular point of the recurrence
and gives the formula at every complex parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset Polynomial

namespace OddRow

/-- The first row evaluated against a column, as a polynomial. -/
def rowPoly (q : ℝ) (N j : ℕ) : ℂ[X] :=
  ∑ i : Fin (N+1), C (oddWeight q N i : ℂ) *
    ((∏ r ∈ range i.val, (1 - X * C (q : ℂ)⁻¹ * C ((base q : ℂ)^r))) *
      C (cPoch (base q) (grid q N / q : ℝ) i)⁻¹) *
    C (P q (2*N+1) (2*i.val+1) j : ℂ)

theorem rowPoly_eval (q : ℝ) (u : ℂ) (N j : ℕ) :
    eval u (rowPoly q N j) =
      ∑ i : Fin (N+1), (oddWeight q N i : ℂ) *
        (cPoch (base q) (u / q) i / cPoch (base q) (grid q N / q : ℝ) i) *
        (P q (2*N+1) (2*i.val+1) j : ℂ) := by
  simp only [rowPoly, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    eval_one, cPoch, Normalization.poch, div_eq_mul_inv]

private theorem rowPoly_real (q u : ℝ) (N j : ℕ) :
    eval (u : ℂ) (rowPoly q N j) = (row q u N j : ℂ) := by
  rw [rowPoly_eval, row]
  change _ = Complex.ofRealHom (∑ i : Fin (N+1), oddWeight q N i * edge q (u/q) N i *
    column q N j i)
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change _ = ((oddWeight q N i * edge q (u/q) N i * column q N j i : ℝ) : ℂ)
  simp only [edge, column, Complex.ofReal_mul, Complex.ofReal_div, ofReal_poch]

def productPoly (q : ℂ) (N j : ℕ) : ℂ[X] :=
  ∏ k ∈ range N, (if k < N-j then C (q^(2*(k+1)))*X-1 else C (q^(2*(k+1)))-X) *
    C (q^(2*(k+1)+1)-1)⁻¹

private theorem productPoly_eval (q u : ℂ) (N j : ℕ) :
    eval u (productPoly q N j) = oddSpectral q u N j := by
  rw [productPoly, eval_prod, oddSpectral]
  refine prod_congr rfl fun k _ => ?_
  split <;> simp [div_eq_mul_inv]

def signedPoly (q : ℂ) (N j : ℕ) : ℂ[X] :=
  if j ≤ N then productPoly q N j else -productPoly q N (2*N+1-j)

theorem signedPoly_eval (q u : ℂ) (N j : ℕ) :
    eval u (signedPoly q N j) = oddSigned q u N j := by
  unfold signedPoly oddSigned
  split <;> simp only [productPoly_eval, eval_neg]

private theorem regular {q : ℝ} (hq : 1 < q) (N m : ℕ) :
    (1-(q:ℂ)^2*(q^(2*m+1):ℝ)) * (1-(q^(2*m+1):ℝ)/(q:ℂ)^(2*N)) ≠ 0 := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have ha : 1-q^2*q^(2*m+1) ≠ 0 := by
    rw [← pow_add]
    exact sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne
  have hb : 1-q^(2*m+1)/q^(2*N) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hp := (eq_div_iff (pow_ne_zero (2*N) hq0)).mp he
    rw [one_mul] at hp
    have := (pow_right_strictMono₀ hq).injective hp
    omega
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_sub,
    Complex.ofReal_div] using Complex.ofReal_ne_zero.mpr (mul_ne_zero ha hb)

private theorem grid_eval {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2*N+1) (m : ℕ) :
    (row q (q^(2*m+1)) N j : ℂ) =
      oddSigned q (q^(2*m+1):ℝ) N j * (P q (2*N+1) 0 j : ℂ) := by
  induction m with
  | zero =>
    rw [show 2*0+1 = 1 by rfl, pow_one, row_at_q hq hj, oddSigned_at_q hq hj]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
  | succ m ih =>
    have hs := congrArg Complex.ofReal (row_shift hq (q^(2*m+1)) hj)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div] at hs
    rw [show q^(2*(m+1)+1) = q^2*q^(2*m+1) by
      rw [← pow_add, show 2*(m+1)+1 = 2+(2*m+1) by omega]]
    apply mul_left_cancel₀ (regular hq N m)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at ih ⊢
    rw [← mul_assoc _ (oddSigned _ _ _ _), oddSigned_shift hq _ hj, hs, ih, mul_assoc]

/-- The first-row spectral identity, including both halves of the spectrum. -/
theorem rowPoly_eq {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2*N+1) :
    rowPoly q N j = signedPoly q N j * C (P q (2*N+1) 0 j : ℂ) := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun m : ℕ => ((q^(2*m+1):ℝ):ℂ)) := by
    intro i k he
    have := (pow_right_strictMono₀ hq).injective (Complex.ofReal_injective he)
    omega
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨m, rfl⟩
  change eval _ _ = eval _ _
  rw [rowPoly_real, eval_mul, signedPoly_eval, eval_C]
  exact grid_eval hq hj m

end OddRow

/-- Evaluation of row zero of the odd-degree block at any complex parameter. -/
theorem odd_first_row {q : ℝ} (hq : 1 < q) (u : ℂ) {N j : ℕ} (hj : j ≤ 2*N+1) :
    (∑ i : Fin (N+1), (oddWeight q N i : ℂ) *
      (cPoch (base q) (u / q) i / cPoch (base q) (grid q N / q : ℝ) i) *
      (P q (2*N+1) (2*i.val+1) j : ℂ)) =
    oddSigned q u N j * (P q (2*N+1) 0 j : ℂ) := by
  rw [← OddRow.rowPoly_eval, OddRow.rowPoly_eq hq hj, eval_mul, OddRow.signedPoly_eval, eval_C]

end RamifiedSiegelSeries

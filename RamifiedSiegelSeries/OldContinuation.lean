module

public import RamifiedSiegelSeries.OldHyper
public import RamifiedSiegelSeries.ComplexKernel
public import RamifiedSiegelSeries.Complex

/-!
# Clearing the parameter denominators of the asymmetric kernel

In row `i` the denominator is the product of `X - b^(r+1)` for `r < i`.
For the reciprocal parameter in the summand of order `k` we use the same
construction, multiplied by `X^(i-k)`. This works because the factor
indexed by `i` terminates the sum at `k = i` at the latest.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Polynomial Finset

/-- Polynomial obtained by clearing the reciprocal parameter in a shifted factorial. -/
def reciprocalPoch (b y : ℝ) (i : ℕ) : ℝ[X] :=
  ∏ r ∈ range i, (X - C (y * b^r))

def oldDenominator (q : ℝ) (i : ℕ) : ℝ[X] :=
  reciprocalPoch (base q) (base q) i

def oldTermPoly (q : ℝ) (N i j k : ℕ) : ℝ[X] :=
  let b := base q
  let a := grid q N
  let x := grid q i
  let y := grid q j
  if k ≤ i then
    C (poch b (1/(q*a)) i) *
    (pochPoly b x 0 j * C (poch b (a*x/q) j)⁻¹) *
    (C (b^k) * pochPoly b (q*a) 0 k * (reciprocalPoch b (a/q) k * X^(i-k)) *
      C (poch b (a/q) k * poch b a k * poch b b k)⁻¹) *
    C (poch b x k * poch b (a/y) k / poch b (a*x/q/y) k)
  else 0

def oldNumerator (q : ℝ) (N i j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (N + 1), oldTermPoly q N i j k

/-- The asymmetric summand at a complex parameter. -/
def cOldHyp (q : ℝ) (u : ℂ) (N i j k : ℕ) : ℂ :=
  let b : ℂ := base q
  let a : ℂ := grid q N
  let x : ℂ := grid q i
  let y : ℂ := grid q j
  (cPoch b (1/(q*a)) i / cPoch b (b/u) i) *
  (cPoch b (u*x) j / cPoch b (a*x/q) j) *
  (b^k * cPoch b (u*q*a) k * cPoch b (a/(u*q)) k /
    (cPoch b (a/q) k * cPoch b a k * cPoch b b k)) *
  (cPoch b x k * cPoch b (a/y) k / cPoch b (a*x/q/y) k)

/-- The original asymmetric terminating series with its column weight removed. -/
def cOldG (q : ℝ) (u : ℂ) (N i j : ℕ) : ℂ :=
  ∑ k ∈ range (N + 1), cOldHyp q u N i j k

private theorem eval_reciprocal {u : ℂ} (hu0 : u ≠ 0) (b y : ℝ) (i : ℕ) :
    specialize u (reciprocalPoch b y i) = u ^ i * cPoch b (y/u) i := by
  simp only [reciprocalPoch, map_prod, map_sub, specialize_X, specialize_C,
    Complex.ofReal_mul, Complex.ofReal_pow]
  trans ∏ r ∈ range i, u * (1 - y / u * (b : ℂ) ^ r)
  · refine prod_congr rfl fun r _ => ?_
    field_simp
  · rw [prod_mul_distrib, prod_const, card_range]
    rfl

theorem cOldDenominator_ne {q : ℝ} {u : ℂ} (hu0 : u ≠ 0) (i : ℕ)
    (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    specialize u (oldDenominator q i) ≠ 0 := by
  rw [oldDenominator, eval_reciprocal hu0]
  exact mul_ne_zero (pow_ne_zero _ hu0) hd

private theorem eval_forward (u : ℂ) (b y : ℝ) (i : ℕ) :
    specialize u (pochPoly b y 0 i) = cPoch b (u * y) i := by
  simp only [pochPoly, Nat.Ico_zero_eq_range, map_prod, map_sub, map_one, map_mul,
    specialize_X, specialize_C, Complex.ofReal_pow,
    cPoch, Normalization.poch, mul_assoc]

private theorem term_scalar {a b d e f g h p r s t w : ℂ} (hd : d ≠ 0)
    (hp : p * r = s) :
    a * (b * t⁻¹) * (e * f * (p * g * r) * h⁻¹) * w =
      s * d * (a / d * (b / t) * (e * f * g / h) * w) := by
  rw [mul_right_comm p g r, hp]
  simp only [div_eq_mul_inv]
  field_simp

private theorem oldTermPoly_eval {q : ℝ} (hq : 1 < q) {u : ℂ} (hu0 : u ≠ 0)
    (N i j k : ℕ) (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    specialize u (oldTermPoly q N i j k) =
      specialize u (oldDenominator q i) * cOldHyp q u N i j k := by
  simp only [oldTermPoly]
  split
  · rename_i hi
    simp only [oldDenominator, map_mul, map_pow, specialize_X, specialize_C,
      eval_reciprocal hu0, eval_forward, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_div, Complex.ofReal_one, ofReal_poch, cOldHyp]
    rw [← mul_assoc u (q : ℂ) (grid q N), div_div (grid q N : ℂ) q u, mul_comm (q : ℂ) u]
    exact term_scalar hd (by rw [← pow_add, Nat.add_sub_of_le hi])
  · rename_i hi
    have hz : cPoch (base q) (grid q i) k = 0 := by
      rw [← ofReal_poch]
      have : poch (base q) (grid q i) k = 0 :=
        prod_eq_zero (mem_range.mpr (show i < k by omega))
          (by simp [Kernel.base_pow, (Kernel.grid_pos hq i).ne'])
      rw [this, Complex.ofReal_zero]
    simp [cOldHyp, hz]

theorem cOldG_eval {q : ℝ} (hq : 1 < q) {u : ℂ} (hu0 : u ≠ 0)
    (N i j : ℕ) (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    cOldG q u N i j = specialize u (oldNumerator q N i j) /
      specialize u (oldDenominator q i) := by
  rw [eq_div_iff (cOldDenominator_ne hu0 i hd), mul_comm, oldNumerator, cOldG, map_sum, mul_sum]
  exact sum_congr rfl fun k _ => (oldTermPoly_eval hq hu0 N i j k hd).symm

private theorem ofReal_oldG (q u : ℝ) (N i j : ℕ) :
    (oldG q u N i j : ℂ) = cOldG q u N i j := by
  change Complex.ofRealHom (∑ k ∈ range (N+1), oldHyp q u N i j k) = _
  rw [map_sum, cOldG]
  refine sum_congr rfl fun k _ => ?_
  change (oldHyp q u N i j k : ℂ) = _
  simp only [oldHyp, cOldHyp, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_one, ofReal_poch]

private theorem real_regular {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (i : ℕ) :
    cPoch (base q) ((base q : ℂ)/u) i ≠ 0 := by
  rw [← Complex.ofReal_div, ← ofReal_poch, Complex.ofReal_ne_zero]
  refine prod_ne_zero_iff.mpr fun r _ => sub_ne_zero.mpr fun h => ?_
  rw [div_mul_eq_mul_div, ← pow_succ', Kernel.base_pow, eq_div_iff hu0, one_mul] at h
  apply hu (r+1) 0
  rw [h, inv_mul_cancel₀ (Kernel.grid_pos hq _).ne']
  simp [grid]

theorem oldNumerator_eval {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (N i j : ℕ) :
    eval u (oldNumerator q N i j) = eval u (oldDenominator q i) * oldG q u N i j := by
  have he (p : ℝ[X]) : ((eval u p : ℝ) : ℂ) = specialize u p :=
    (eval₂_at_apply Complex.ofRealHom u).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, he, he, ofReal_oldG, cOldG_eval hq (Complex.ofReal_ne_zero.mpr hu0)
    N i j (real_regular hq hu hu0 i), mul_div_cancel₀ _ (cOldDenominator_ne
      (Complex.ofReal_ne_zero.mpr hu0) i (real_regular hq hu hu0 i))]

end RamifiedSiegelSeries

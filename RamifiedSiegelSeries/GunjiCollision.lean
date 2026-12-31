module

public import RamifiedSiegelSeries.GunjiReflection
public import RamifiedSiegelSeries.ContinuedReflection

/-!
# Polynomial transfer through collisions of the Gunji spectrum

Use the scalar-free continuation of the q-Krawtchouk intertwiner and
reciprocate the row monomials of the triangular matrix. The generic
transfer then interpolates to a polynomial matrix identity. In particular
its specialization needs neither simple spectrum nor division by an
eigenvalue, even when a triangular eigenbasis cannot be used.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Polynomial

variable {q : ℝ} {χ β x u : ℂ} {n : ℕ}

/-- The row parameter of the quadratic cusp operator as an indeterminate. -/
def cuspPoly (q χ : ℂ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X] :=
  Matrix.of fun i j => X^i.val * Polynomial.C (M q 1 χ n i j)

/-- Reciprocating the row monomials clears the reflected parameter. -/
def reversePoly (q χ : ℂ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X] :=
  Matrix.of fun i j => X^(n-i.val) * Polynomial.C (M q (q^(n+1)) χ n i j)

/-- The polynomial q-Krawtchouk intertwiner at u = X²/q^(n+1). -/
def kernelPoly (q : ℝ) (β : ℂ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X] :=
  Matrix.of fun i j =>
    (continuedMatrixPoly q β n i j).comp (X^2 * Polynomial.C ((q:ℂ)^(n+1))⁻¹)

theorem cuspPoly_eval (q x χ : ℂ) (n : ℕ) (i j : Fin (n+1)) :
    (cuspPoly q χ n i j).eval x = M q x χ n i j := by
  simp only [cuspPoly,of_apply,eval_mul,eval_pow,eval_X,eval_C,M_apply,entry]
  split <;> ring

theorem reversePoly_eval (q χ : ℂ) (hx : x ≠ 0) (n : ℕ) (i j : Fin (n+1)) :
    (reversePoly q χ n i j).eval x = x^n * M q (q^(n+1)/x) χ n i j := by
  simp only [reversePoly,of_apply,eval_mul,eval_pow,eval_X,eval_C,M_apply,entry]
  rw [pow_sub₀ _ hx (show i.val ≤ n by omega),div_pow]
  split <;> ring

theorem kernelPoly_eval (hq : 1 < q) (hx : x^2 = (q:ℂ)^(n+1)*u)
    (β : ℂ) (i j : Fin (n+1)) :
    (kernelPoly q β n i j).eval x = continuedCore q u β n i j := by
  rw [kernelPoly,of_apply,eval_comp,eval_mul,eval_pow,eval_X,eval_C,hx,mul_comm _ u,
    mul_inv_cancel_right₀ (pow_ne_zero _ (Full.nz hq)), continuedMatrixPoly_eval]

private def axis (m : ℕ) : ℂ := Complex.I * (((m:ℝ)+1 : ℝ) : ℂ)

private theorem axis_injective : Function.Injective axis := by
  intro a b h
  exact Nat.cast_injective (R := ℝ) (add_right_cancel
    (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)))

private theorem axis_eq (m : ℕ) :
    axis m ^ 2 = ((-((m:ℝ)+1)^2 : ℝ) : ℂ) := by
  rw [axis,mul_pow,Complex.I_sq,neg_one_mul,Complex.ofReal_neg,Complex.ofReal_pow]

private theorem axis_simple (hq : 1 < q) (m n : ℕ) : Simple q (axis m) n := by
  intro i j hij _
  apply d_ne (good_of_real hq) hij
  rw [axis_eq,← Complex.ofReal_pow,Ne,Complex.ofReal_inj]
  have : 0 < q := zero_lt_one.trans hq
  exact ne_of_lt (lt_trans (neg_neg_of_pos (by positivity)) (by positivity))

private theorem negative_regular (hq : 1 < q) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Full.Regular q (((-a : ℝ) : ℂ)*q/(q:ℂ)^n) n ∧
      ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*((-a : ℝ) : ℂ))) k.val ≠ 0 := by
  have hq0 := zero_lt_one.trans hq
  constructor
  · intro k _
    have h : 0 < 1+q*(a*q/q^n)*(q^2)^k := by positivity
    simpa only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, neg_mul, neg_div, mul_neg,
      sub_neg_eq_add] using Complex.ofReal_ne_zero.mpr h.ne'
  · intro k
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h : 0 < 1+q/(q^n*a)*(q^2)^j := by positivity
    simpa only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, neg_mul, div_neg, mul_neg,
      sub_neg_eq_add] using Complex.ofReal_ne_zero.mpr h.ne'

private theorem axis_transfer (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (m n : ℕ) :
    ∃ u : ℂ, axis m ^ 2 = (q:ℂ)^(n+1)*u ∧
      (axis m ^ n) • ((M q ((q:ℂ)^(n+1)/axis m) χ n)ᵀ * continuedCore q u β n) =
        ((q:ℂ)^τ n) • (continuedCore q u β n * (M q (axis m) χ n)ᵀ) := by
  have hq0 := zero_lt_one.trans hq
  let a := ((m:ℝ)+1)^2 / q^(n+1)
  have ha : 0 < a := by unfold a; positivity
  let u := ((-a : ℝ) : ℂ)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ha.ne')
  have hx : axis m ^ 2 = (q:ℂ)^(n+1) * u := by
    rw [axis_eq,← Complex.ofReal_pow, show u = ((-a : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_mul,Complex.ofReal_inj]
    unfold a
    field_simp
  have hx0 : axis m ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity))
  obtain ⟨hr,hd⟩ := negative_regular hq ha n
  have ht := raw_transfer hq hb hβ hu hx hr hd (axis_simple hq m n)
  rw [rawMatrix_continued hq hu hr,continuedM,Matrix.mul_smul,Matrix.smul_mul,
    smul_comm _ (continuedScalar _ _ _)] at ht
  have he := smul_right_injective _ (continuedScalar_ne_of hq (fullEigen hq hu hr)) ht
  refine ⟨u,hx,?_⟩
  rw [he,smul_smul,mul_div_cancel₀ _ (pow_ne_zero _ hx0)]

/-- Transfer in ℂ[X]. This includes the parameter zero, the poles of the
normalization and all collisions of the auxiliary spectrum. -/
theorem polynomial_transfer (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q) (n : ℕ) :
    (reversePoly q χ n)ᵀ * kernelPoly q β n =
      Polynomial.C ((q:ℂ)^τ n) • (kernelPoly q β n * (cuspPoly q χ n)ᵀ) := by
  ext i j : 1
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective axis_injective).mono ?_
  rintro _ ⟨m,rfl⟩
  obtain ⟨u,hx,ht⟩ := axis_transfer hq hb hβ m n
  have hx0 : axis m ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity))
  have he := congrArg (fun A : Square n => A i j) ht
  simpa only [Set.mem_ofPred_eq,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,transpose_apply,
    eval_mul,eval_C,eval_finsetSum,cuspPoly_eval,reversePoly_eval _ _ hx0,kernelPoly_eval hq hx,
    Finset.mul_sum,mul_assoc] using he

/-- The scalar-free q-Krawtchouk intertwiner at arbitrary nonzero X. -/
theorem core_transfer (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hx : x ≠ 0) (hX : x^2 = (q:ℂ)^(n+1)*u) :
    (M q ((q:ℂ)^(n+1)/x) χ n)ᵀ * continuedCore q u β n =
      ((q:ℂ)^τ n / x^n) • (continuedCore q u β n * (M q x χ n)ᵀ) := by
  ext i j
  have he := congrArg (fun A => Polynomial.eval x (A i j)) (polynomial_transfer hq hb hβ n)
  rw [Matrix.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (pow_ne_zero n hx)
  rw [← mul_assoc _ (_/_),mul_div_cancel₀ _ (pow_ne_zero _ hx)]
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,transpose_apply,eval_mul,eval_C,
    eval_finsetSum,cuspPoly_eval,reversePoly_eval _ _ hx,kernelPoly_eval hq hX,
    Finset.mul_sum,mul_assoc] using he

/-- Restoring a common scalar preserves the transfer relation. -/
theorem continued_transfer (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hx : x ≠ 0) (hX : x^2 = (q:ℂ)^(n+1)*u) :
    (M q ((q:ℂ)^(n+1)/x) χ n)ᵀ * continuedM q u β n =
      ((q:ℂ)^τ n / x^n) • (continuedM q u β n * (M q x χ n)ᵀ) := by
  rw [continuedM,Matrix.mul_smul,Matrix.smul_mul,core_transfer hq hb hβ hx hX,smul_comm]

/-- Only regularity of the terminating kernel is required. The
q-Krawtchouk eigenvalue ratios need not be defined at this point. -/
theorem raw_transfer_collision (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : x^2 = (q:ℂ)^(n+1)*u)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) :
    (M q ((q:ℂ)^(n+1)/x) χ n)ᵀ * rawMatrix q u β n =
      ((q:ℂ)^τ n / x^n) • (rawMatrix q u β n * (M q x χ n)ᵀ) := by
  have hx : x ≠ 0 := fun he ↦ (mul_ne_zero (pow_ne_zero _ (Full.nz hq)) hu)
    (by rw [← hX,he]; norm_num)
  rw [rawMatrix_continued hq hu hr,continued_transfer hq hb hβ hx hX]

end RamifiedSiegelSeries.Gunji

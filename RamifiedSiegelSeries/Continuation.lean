module

public import RamifiedSiegelSeries.KernelTerms
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial continuation of the terminating kernel

Cancel the two shifted factorials involving the parameter **before**
specializing it. This defines the kernel over the entire parameter line,
including the points at which the terminating series has removable poles.
All inverses in the coefficients below are scalars, independent of `X`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset Polynomial

/-- The tail of a shifted factorial in the polynomial variable. -/
def pochPoly (b y : ℝ) (k i : ℕ) : Polynomial ℝ :=
  ∏ r ∈ Ico k i, (1 - X * C (y * b ^ r))

theorem pochPoly_eval (u b y : ℝ) (k i : ℕ) :
    eval u (pochPoly b y k i) = ∏ r ∈ Ico k i, (1 - u * y * b ^ r) := by
  simp only [pochPoly, eval_prod, eval_sub, eval_one, eval_mul, eval_X, eval_C, mul_assoc]

@[simp] theorem pochPoly_eval_zero (u b y : ℝ) (i : ℕ) :
    eval u (pochPoly b y 0 i) = poch b (u * y) i := by
  rw [pochPoly_eval, Nat.Ico_zero_eq_range, poch]

theorem pochPoly_cancel (u b y : ℝ) {k i : ℕ} (hi : k ≤ i) :
    poch b (u * y) k * eval u (pochPoly b y k i) = poch b (u * y) i := by
  rw [pochPoly_eval]
  exact prod_range_mul_prod_Ico _ hi

/-- A summand after cancellation. The cutoff expresses the termination from
the two upper parameters indexed by `i` and `j`. -/
def hypPoly (q : ℝ) (N i j k : ℕ) : Polynomial ℝ :=
  if k ≤ i ∧ k ≤ j then
    C (base q ^ (i * j) /
      (poch (base q) (grid q N / q) i * poch (base q) (grid q N / q) j) *
      (base q ^ k / (poch (base q) (grid q N) k * poch (base q) (base q) k)) *
      (poch (base q) (grid q i) k * poch (base q) (grid q j) k)) *
      pochPoly (base q) (q * grid q N) 0 k * pochPoly (base q) q 0 k *
      pochPoly (base q) (grid q j) k i * pochPoly (base q) (grid q i) k j
  else 0

theorem hypPoly_eval {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (N i j k : ℕ) :
    eval u (hypPoly q N i j k) = hyp q u N i j k := by
  have hne (r : ℕ) : poch (base q) (u * grid q r) k ≠ 0 :=
    prod_ne_zero_iff.mpr fun t _ => Kernel.safe hq hu r t
  unfold hypPoly
  split
  · rename_i h
    simp only [eval_mul, eval_C, pochPoly_eval_zero]
    unfold hyp hypCoeff
    rw [eq_div_iff (mul_ne_zero (hne i) (hne j)),
      ← pochPoly_cancel u (base q) (grid q j) h.1,
      ← pochPoly_cancel u (base q) (grid q i) h.2,
      ← mul_assoc u q (grid q N)]
    simp only [div_eq_mul_inv]
    ring
  · rename_i h
    rw [eval_zero]
    by_cases hi : i < k
    · exact (Kernel.hyp_zero hq N j hi).symm
    · rw [hyp_symm]
      exact (Kernel.hyp_zero hq N i (show j < k by omega)).symm

/-- Polynomial continuation of the symmetric kernel. -/
def kernelPoly (q : ℝ) (N i j : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (N + 1), hypPoly q N i j k

theorem kernelPoly_eval {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (N i j : ℕ) :
    eval u (kernelPoly q N i j) = G q u N i j := by
  rw [kernelPoly, eval_finsetSum, G]
  exact sum_congr rfl fun k _ => hypPoly_eval hq hu N i j k

/-- The negative grid is infinite and avoids all exceptional parameters. -/
theorem eq_of_generic {q : ℝ} (hq : 1 < q) {p r : Polynomial ℝ}
    (h : ∀ u, Generic q u → eval u p = eval u r) : p = r := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun i => -grid q i) := by
    intro i j hij
    exact (show StrictMono (grid q) from fun _ _ h' => Kernel.grid_lt hq h').injective
      (neg_injective hij)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨i, rfl⟩
  apply h
  intro m n
  exact ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Kernel.grid_pos hq i))
    (Kernel.grid_pos hq m)).trans (Kernel.grid_pos hq n)).ne

theorem kernelPoly_symm {q : ℝ} (hq : 1 < q) (N i j : ℕ) :
    kernelPoly q N i j = kernelPoly q N j i := by
  apply eq_of_generic hq
  intro u hu
  rw [kernelPoly_eval hq hu, kernelPoly_eval hq hu, G_symm]

theorem kernelPoly_zero_col {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    eval u (kernelPoly q N i 0) = poch (base q) u i / poch (base q) (grid q N / q) i := by
  have he : kernelPoly q N i 0 =
      pochPoly (base q) 1 0 i * C (poch (base q) (grid q N / q) i)⁻¹ := by
    apply eq_of_generic hq
    intro t ht
    rw [kernelPoly_eval hq ht, G_zero_col, eval_mul, eval_C, pochPoly_eval_zero, mul_one,
      div_eq_mul_inv]
  rw [he, eval_mul, eval_C, pochPoly_eval_zero, mul_one]
  simp only [div_eq_mul_inv]

end RamifiedSiegelSeries

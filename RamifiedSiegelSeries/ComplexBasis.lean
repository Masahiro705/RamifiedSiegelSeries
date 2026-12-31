module

public import RamifiedSiegelSeries.Spectrum
public import Mathlib.Basic.Complex.Basic

/-!
# The eigenbases over the complex numbers

The scalar `β` restores the row factors removed from the difference equation.
We first cancel those factors from a putative linear relation. Its real and
imaginary parts are real linear relations, both trivial by the real basis theorem.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

private theorem complex_independent {n : ℕ} {v : Fin (n + 1) → Vec n}
    (hv : LinearIndependent ℝ v) (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) :
    LinearIndependent ℂ (fun j i => d i * (v j i : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro a ha j
  have h (i : Fin (n + 1)) : ∑ k, a k * (v k i : ℂ) = 0 := by
    apply mul_left_cancel₀ (hd i)
    rw [mul_zero, mul_sum]
    have hi := congrArg (LinearMap.proj i : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) ha
    rw [map_sum, map_zero] at hi
    simpa only [map_smul, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm (d i)]
      using hi
  apply Complex.ext
  · refine hv (fun k => (a k).re) ?_ j
    funext i
    have hr := congrArg Complex.reAddGroupHom (h i)
    rw [map_sum, map_zero] at hr
    simpa [sum_apply, Complex.mul_re] using hr
  · refine hv (fun k => (a k).im) ?_ j
    funext i
    have hi := congrArg Complex.imAddGroupHom (h i)
    rw [map_sum, map_zero] at hi
    simpa [sum_apply, Complex.mul_im] using hi

/-- Complete column with the original row factor. -/
def cFullCol (q : ℝ) (β : ℂ) (n j : ℕ) (i : Fin (n + 1)) : ℂ :=
  β ^ i.val * (fullCol q n j i : ℂ)

/-- Restriction of the complex column to the even rows. -/
def cEvenCol (q : ℝ) (β : ℂ) (N j : ℕ) (i : Fin (N + 1)) : ℂ :=
  β ^ (2 * i.val) * (evenCol q N j i : ℂ)

theorem cFullCol_independent {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin (n + 1) => cFullCol q β n j) :=
  complex_independent (fullCol_independent hq n) (fun i => β ^ i.val)
    (fun _ => pow_ne_zero _ hβ)

theorem cEvenCol_independent {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (N : ℕ) :
    LinearIndependent ℂ (fun j : Fin (N + 1) => cEvenCol q β N j) :=
  complex_independent (evenCol_independent hq N) (fun i => β ^ (2 * i.val))
    (fun _ => pow_ne_zero _ hβ)

/-- Full complex basis for any nonzero row parameter. -/
def cFullBasis {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (cFullCol_independent hq hβ n)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp] theorem cFullBasis_apply {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0)
    (n : ℕ) (j : Fin (n + 1)) : cFullBasis hq hβ n j = cFullCol q β n j := by
  simp [cFullBasis]

/-- The first `N + 1` columns form a basis on the even rows. -/
def cEvenBasis {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0) (N : ℕ) :
    Module.Basis (Fin (N + 1)) ℂ (Fin (N + 1) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (cEvenCol_independent hq hβ N)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp] theorem cEvenBasis_apply {q : ℝ} {β : ℂ} (hq : 1 < q) (hβ : β ≠ 0)
    (N : ℕ) (j : Fin (N + 1)) : cEvenBasis hq hβ N j = cEvenCol q β N j := by
  simp [cEvenBasis]

end RamifiedSiegelSeries

module

public import RamifiedSiegelSeries.GlobalPrimitive
public import RamifiedSiegelSeries.GlobalGauss
public import RamifiedSiegelSeries.GlobalRamifiedAction
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Primitive normalization and the completed ramified functional equation

The oriented primitive rows retain both signs. Values of a quotient
at its denominator zeros are Lean's total division. The identities
with no exceptions use the entire, L-completed numerators.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex Filter DirichletCharacter
open scoped UpperHalfPlane Topology

variable (z : ℍ) {s : ℂ}

private theorem twice_re (hs : 1 < s.re) : 1 < (2*s).re := by
  rw [two_mul,add_re]; linarith

theorem zeta_meromorphic : Meromorphic riemannZeta := by
  intro t
  have h := ((differentiable_LFunctionTrivChar₁ 1).analyticAt t).meromorphicAt.div
    (((differentiable_id.sub_const (1:ℂ)).analyticAt t).meromorphicAt)
  apply h.congr
  have he : ∀ᶠ u : ℂ in 𝓝[≠] t, u ≠ 1 := by
    by_cases ht : t = 1
    · subst t; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds ht).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with u hu
  simp only [Pi.div_apply,LFunctionTrivChar₁,Function.update_of_ne hu,id,
    LFunctionTrivChar,LFunction_modOne_eq]
  field_simp [sub_ne_zero.mpr hu]

def primitive (s : ℂ) := completed z s / riemannZeta (2*s)

theorem primitive_meromorphic : Meromorphic (primitive z) :=
  (completed_meromorphic z).div (show Meromorphic (riemannZeta ∘ (fun t : ℂ => 2*t)) from
    fun t => (zeta_meromorphic _).comp_analyticAt (g := fun x => 2*x)
      ((differentiable_id.const_mul (2:ℂ)).analyticAt t))

theorem primitive_eq (hs : 1 < s.re) : primitive z s = primitiveSum z 1 s := by
  rw [primitive,completed_primitive z hs]
  exact mul_div_cancel_left₀ _ (riemannZeta_ne_zero_of_one_lt_re (twice_re hs))

theorem primitive_reflection (h : riemannZeta (2*s) ≠ 0)
    (h' : riemannZeta (2*(1-s)) ≠ 0) :
    riemannZeta (2*(1-s)) * primitive z (1-s) = riemannZeta (2*s) * primitive z s := by
  rw [primitive,primitive,completed_reflection]
  field_simp

variable (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2)

include h2 in
theorem legendre_fourier : FourierTwist p (legendre p) (gaussFactor p) :=
  ⟨twist_norm_le_one p _ (legendre_mul p),legendre_zero p,gaussFactor_ne_zero p h2,
    legendre_gauss p h2⟩

def factor (s : ℂ) := LFunction (legendreChar p) (2*s)

def primitiveA (s : ℂ) := cuspA p (legendre p) z s / factor p s

def primitiveB (s : ℂ) := cuspB p (legendre p) z s / factor p s

theorem factor_eq (hs : 1 < s.re) :
    factor p s = ∑' n : ℕ, legendre p n / (n:ℂ)^(2*s) := by
  rw [factor,LFunction_eq_LSeries _ (twice_re hs),LSeries]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn]
  rfl

theorem factor_ne_zero (hs : 1 < s.re) : factor p s ≠ 0 := by
  rw [factor,LFunction_eq_LSeries _ (twice_re hs)]
  exact LSeries_ne_zero_of_one_lt_re _ (twice_re hs)

include h2

theorem factor_diff : Differentiable ℂ (factor p) :=
  (differentiable_LFunction (legendreChar_ne_one p h2)).comp (differentiable_id.const_mul _)

theorem primitiveA_meromorphic : Meromorphic (primitiveA z p) := fun t =>
  (((legendre_fourier p h2).cuspA_diff z).analyticAt t).meromorphicAt.div
    (((factor_diff p h2).analyticAt t).meromorphicAt)

theorem primitiveB_meromorphic : Meromorphic (primitiveB z p) := fun t =>
  (((legendre_fourier p h2).cuspB_diff z).analyticAt t).meromorphicAt.div
    (((factor_diff p h2).analyticAt t).meromorphicAt)

theorem primitiveA_eq (hs : 1 < s.re) :
    primitiveA z p s = primitiveSum z (leftTwist p (legendre p)) s := by
  rw [primitiveA,(legendre_fourier p h2).cuspA_eq z hs,leftTwist_primitive p _ z (legendre_mul p) hs,
    ← factor_eq p hs,mul_div_cancel_left₀ _ (factor_ne_zero p hs)]

theorem primitiveB_eq (hs : 1 < s.re) :
    primitiveB z p s = primitiveSum (dilate p z) (rightTwist p (legendre p)) s := by
  rw [primitiveB,(legendre_fourier p h2).cuspB_eq z hs,
    rightTwist_primitive p _ (dilate p z) (legendre_mul p) hs,
    ← factor_eq p hs,mul_div_cancel_left₀ _ (factor_ne_zero p hs)]

theorem ramified_reflection (s : ℂ) :
    gaussFactor p * cuspA p (legendre p) z (1-s) = (p:ℂ)^s * cuspB p (legendre p) z s :=
  (legendre_fourier p h2).reflection z s

theorem primitive_ramified_reflection (h : factor p s ≠ 0) (h' : factor p (1-s) ≠ 0) :
    gaussFactor p * factor p (1-s) * primitiveA z p (1-s) =
      (p:ℂ)^s * factor p s * primitiveB z p s := by
  rw [primitiveA,primitiveB,mul_assoc,mul_div_cancel₀ _ h',mul_assoc,mul_div_cancel₀ _ h]
  exact ramified_reflection z p h2 s

theorem ramified_fricke (s : ℂ) :
    cuspA p (legendre p) (fricke p z) s = cuspB p (legendre p) z s := by
  have h := legendre_fourier p h2
  refine congrFun (continue_eq (h.cuspA_diff _) (h.cuspB_diff _) ?_) s
  intro t ht
  rw [h.cuspA_eq _ ht,h.cuspB_eq _ ht,leftTwist_fricke]

end RamifiedSiegelSeries.Elliptic

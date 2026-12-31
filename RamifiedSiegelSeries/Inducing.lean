module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import RamifiedSiegelSeries.HaarScalar
public import RamifiedSiegelSeries.SectionGauss
public import RamifiedSiegelSeries.StandardSection
public import RamifiedSiegelSeries.StablePolynomial

/-!
# Centered complex parameter in the Siegel principal series

We parametrize the bottom-right determinant by the inverse absolute value.
The Jacobian of the intertwining integral changes the centered exponent
from `s` to `-s`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {m : F → ℝ} {ω : F → ℂ}

/-- Centered quasi-character, extended by zero at zero. -/
def inducing (ω : F → ℂ) (m : F → ℝ) (n : ℕ) (s : ℂ) (x : F) : ℂ :=
  if x = 0 then 0 else ω x * (m x : ℂ) ^ (s + ((n : ℂ) + 1) / 2)

@[simp] theorem inducing_zero (ω : F → ℂ) (m : F → ℝ) (n : ℕ) (s : ℂ) :
    inducing ω m n s 0 = 0 := by simp [inducing]

theorem inducing_unit (hm : InverseNorm π m) (n : ℕ) (s : ℂ) {a : O} (ha : IsUnit a) :
    inducing ω m n s (algebraMap O F a) = ω (algebraMap O F a) := by
  rw [inducing, ite_eq_right (ha.map (algebraMap O F)).ne_zero, hm.2.1 _ ha,
    Complex.ofReal_one, Complex.one_cpow, mul_one]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] [Finite (Level π 1)]

theorem TameQuadratic.inducing_tame (hω : TameQuadratic π ω)
    (hp : Irreducible π) (hm : InverseNorm π m) (n : ℕ) (s : ℂ) :
    TameQuadratic π (inducing ω m n s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [inducing, ite_eq_right (mul_ne_zero hx hy), inducing, ite_eq_right hx, inducing, ite_eq_right hy,
      hω.1, hm.1, Complex.ofReal_mul, Complex.ofReal_mul_cpow
        (hm.pos hp hx).le]
    ring
  · intro t ht
    have hz := IsLocalRing.isUnit_or_isUnit_of_add_one
      (show t + -(t - 1) = 1 by rw [← sub_eq_add_neg, sub_sub_cancel])
    have hu := hz.resolve_right (fun h => hp.not_isUnit (isUnit_of_dvd_unit (dvd_neg.mpr ht) h))
    rw [inducing_unit hm n s hu, hω.2.1 _ ht]
  · intro a ha
    rw [inducing_unit hm n s ha, hω.2.2.1 _ ha]
  · obtain ⟨a,ha,hne⟩ := hω.2.2.2
    exact ⟨a,ha,by rw [inducing_unit hm n s ha]; exact hne⟩

theorem TameQuadratic.inducing_dual (hω : TameQuadratic π ω)
    (hp : Irreducible π) (hm : InverseNorm π m) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (n : ℕ) (s : ℂ) :
    ∀ x, x ≠ 0 → inducing ω m n (-s) x = inducing ω m n s x⁻¹ * (m x : ℂ)^(n+1) := by
  intro x hx
  have hi : m x⁻¹ = (m x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hm.1, inv_mul_cancel₀ hx, hm.one])
  have hw : ω x⁻¹ = ω x := by
    have hne : ω x ≠ 0 := fun h => by simpa [h] using hsq x hx
    apply mul_right_cancel₀ hne
    rw [← hω.1, inv_mul_cancel₀ hx, hω.one, ← sq, hsq _ hx]
  rw [inducing, ite_eq_right hx, inducing, ite_eq_right (inv_ne_zero hx), hw, hi, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (hm.pos hp hx).le, ← Complex.cpow_neg, mul_assoc,
    ← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hm.pos hp hx).ne'),
    Nat.cast_add, Nat.cast_one]
  congr 2
  ring

theorem TameQuadratic.inducing_absolute (_hω : TameQuadratic π ω)
    (hp : Irreducible π) (hm : InverseNorm π m) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    {n : ℕ} {s : ℂ} (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    AbsoluteRegion π n (inducing ω m n s) := by
  have hcard : 1 < (Nat.card (Level π 1) : ℝ) := by
    exact_mod_cast residue_card_gt_one (π := π)
      (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hpF := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hnorm := Complex.norm_eq_one_of_pow_eq_one (hsq _ hpF) (by decide)
  rw [AbsoluteRegion, inducing, ite_eq_right hpF, norm_mul, hnorm, one_mul, hm.2.2,
    Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hcard), ← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt hcard
  have he : ((n : ℂ)+1)/2 = (((n : ℝ)+1)/2 : ℝ) := by push_cast; rfl
  have ht : ((n*(n+1)/2 : ℕ) : ℝ) = (n : ℝ)*(n+1)/2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  rw [ht, he, Complex.add_re, Complex.ofReal_re]
  exact hr

end RamifiedSiegelSeries.Local

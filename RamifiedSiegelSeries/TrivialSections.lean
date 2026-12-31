module

public import RamifiedSiegelSeries.CenteredEquation

/-!
# Trivial inducing character on the standard level-one sections

The character on units is trivial, so the hypotheses requiring a
nontrivial quadratic character cannot be used. We verify the inducing
laws and the open cell expansion directly in this setting.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {n : ℕ} {s : ℂ}

theorem unit (hp : Irreducible π) (n : ℕ) (s : ℂ) {a : O} (ha : IsUnit a) :
    centered π (1 : F → ℂ) n s (algebraMap O F a) = 1 :=
  inducing_unit (inverseNorm_spec F hp) n s ha

theorem tame (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (n : ℕ) (s : ℂ) (a : O) (ha : π ∣ a - 1) :
    centered π (1 : F → ℂ) n s (algebraMap O F a) = 1 := by
  have hz := IsLocalRing.isUnit_or_isUnit_of_add_one
    (show a + -(a - 1) = 1 by rw [← sub_eq_add_neg, sub_sub_cancel])
  exact unit hp n s (hz.resolve_right
    (fun h => hp.not_isUnit (isUnit_of_dvd_unit (dvd_neg.mpr ha) h)))

theorem unitParameter (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (n : ℕ) (s : ℂ) : UnitParameter O (centered π (1 : F → ℂ) n s) := by
  have hm := inverseNorm_spec F hp
  constructor
  · intro x y
    unfold centered
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [inducing, ite_eq_right (mul_ne_zero hx hy), inducing, ite_eq_right hx, inducing,
      ite_eq_right hy, hm.1, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (hm.pos hp hx).le]
    simp
  intro a ha
  rw [unit hp n s ha,norm_one]

theorem standard (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (s : ℂ) (t : Fin (n+1)) :
    StandardSection π (centered π (1 : F → ℂ) n s) t (sectionAt π 1 s t) :=
  standardSection_standard hp.not_isUnit (unitParameter F hp n s) (tame F hp n s)
    (fun a ha => by rw [unit hp n s ha,one_pow]) t

theorem dual (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (n : ℕ) (s : ℂ) (x : F) (hx : x ≠ 0) :
    centered π 1 n (-s) x = centered π 1 n s x⁻¹ * (inverseNorm π F x : ℂ)^(n+1) := by
  let m := inverseNorm π F
  have hm : InverseNorm π m := inverseNorm_spec F hp
  unfold centered
  have hi : m x⁻¹ = (m x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hm.1, inv_mul_cancel₀ hx, hm.one])
  rw [inducing, ite_eq_right hx, inducing, ite_eq_right (inv_ne_zero hx), hi, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (hm.pos hp hx).le, ← Complex.cpow_neg, mul_assoc,
    ← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hm.pos hp hx).ne'),
    Nat.cast_add, Nat.cast_one]
  congr 2
  ring

theorem absolute (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    AbsoluteRegion π n (centered π (1 : F → ℂ) n s) := by
  have hm := inverseNorm_spec F hp
  unfold centered
  have hcard : 1 < (Nat.card (Level π 1) : ℝ) := by
    exact_mod_cast residue_card_gt_one (π := π)
      (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hpF := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  rw [AbsoluteRegion, inducing, ite_eq_right hpF, Pi.one_apply, one_mul, hm.2.2,
    Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hcard), ← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt hcard
  have he : ((n : ℂ)+1)/2 = (((n : ℝ)+1)/2 : ℝ) := by push_cast; rfl
  have ht : ((n*(n+1)/2 : ℕ) : ℝ) = (n : ℝ)*(n+1)/2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  rw [ht, he, Complex.add_re, Complex.ofReal_re]
  exact hr

end RamifiedSiegelSeries.Local.Trivial

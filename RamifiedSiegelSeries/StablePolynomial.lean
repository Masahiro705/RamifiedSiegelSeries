module

public import RamifiedSiegelSeries.SiegelPolynomial
public import RamifiedSiegelSeries.ImagePower
public import RamifiedSiegelSeries.LevelCard

/-! # The stable polynomial over a principal local quotient

All primitive characters at a fixed level produce the same polynomial.
In particular characters at different levels need not be matched by hand.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Polynomial

variable {O : Type*} [CommRing O] {π : O} {k n h e d r : ℕ}

theorem residue_card_gt_one [Finite (Level π 1)] (hm : (Ideal.span {π}).IsMaximal) :
    1 < Nat.card (Level π 1) := by
  have : Nontrivial (Level π 1) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [pow_one]; exact hm.ne_top)
  let := Fintype.ofFinite (Level π 1)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

section Single
variable [Finite (Level π 1)] [Fintype (Level π k)] [DecidableEq (Level π k)]
  {ψ χ : AddChar (Level π k) ℂ}

/-- The Fourier polynomial interpolates the normalized representation counts
for every number of hyperbolic planes. -/
theorem siegelPolynomial_density (hm : (Ideal.span {π}).IsMaximal) (hψ : Primitive ψ)
    (T : Matrix (Fin n) (Fin n) (Level π k)) (a : ℕ) :
    eval ((1/(Nat.card (Level π 1):ℂ))^a) (siegelPolynomial (Nat.card (Level π 1)) ψ T) =
      density T a :=
  interpolate hψ (residue_card_gt_one hm) (fun S => imageSize_power hm S.val) T a

theorem independent_character (hm : (Ideal.span {π}).IsMaximal) (hψ : Primitive ψ)
    (hχ : Primitive χ) (T : Matrix (Fin n) (Fin n) (Level π k)) :
    siegelPolynomial (Nat.card (Level π 1)) ψ T = siegelPolynomial (Nat.card (Level π 1)) χ T :=
  siegelPolynomial_unique hχ (residue_card_gt_one hm) (fun S => imageSize_power hm S.val)
    T _ (siegelPolynomial_density hm hψ T)

theorem level_degree [IsDomain O] (hπ : π ≠ 0) (hm : (Ideal.span {π}).IsMaximal)
    (ψ : AddChar (Level π k) ℂ) (T : Matrix (Fin n) (Fin n) (Level π k)) :
    (siegelPolynomial (Nat.card (Level π 1)) ψ T).natDegree ≤ k*n := by
  refine natDegree_sum_le_of_forall_le _ _ fun S _ => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have hc : imageSize S.val ≤ Nat.card (Fin n → Level π k) :=
    Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
  rw [Nat.card_fun, level_card hπ, Nat.card_fin, ← pow_mul] at hc
  simpa only [Nat.log_pow (residue_card_gt_one hm)] using
    Nat.log_mono_right (b := Nat.card (Level π 1)) hc

end Single

variable [IsDomain O] [∀ m, Fintype (Level π m)] [∀ m, DecidableEq (Level π m)]
  {T : Matrix (Fin n) (Fin n) O}

/-- Direct comparison with any earlier level above the bound. Only the
two endpoint characters are required. -/
theorem siegelPolynomial_stable (hπ : π ≠ 0) (hm : (Ideal.span {π}).IsMaximal)
    (hb : PolarBound π h T) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : h+1+min h e ≤ d) (hr : d ≤ r)
    {ψ : AddChar (Level π r) ℂ} {χ : AddChar (Level π d) ℂ} (hψ : Primitive ψ) (hχ : Primitive χ) :
    siegelPolynomial (Nat.card (Level π 1)) ψ (reduceMatrix π r T) =
    siegelPolynomial (Nat.card (Level π 1)) χ (reduceMatrix π d T) := by
  induction r, hr using Nat.le_induction with
  | base => exact independent_character hm hψ hχ _
  | succ k hk ih =>
    rw [siegelPolynomial_level hπ hb he (hd.trans hk) hψ]
    exact ih (lowerChar_primitive hπ hψ)

/-- The degree bound is uniform in the summation level. -/
theorem stable_degree (hπ : π ≠ 0) (hm : (Ideal.span {π}).IsMaximal)
    (hb : PolarBound π h T) (he : (2:O) ∣ π^e ∨ h ≤ e)
    {ψ : AddChar (Level π r) ℂ} (hψ : Primitive ψ) :
    (siegelPolynomial (Nat.card (Level π 1)) ψ (reduceMatrix π r T)).natDegree ≤
      (h+1+min h e)*n := by
  induction r with
  | zero => exact (level_degree hπ hm _ _).trans (Nat.mul_le_mul_right _ (Nat.zero_le _))
  | succ r ih =>
    by_cases hd : h+1+min h e ≤ r
    · rw [siegelPolynomial_level hπ hb he hd hψ]
      exact ih (lowerChar_primitive hπ hψ)
    · exact (level_degree hπ hm _ _).trans (Nat.mul_le_mul_right _ (by omega))

theorem density_stable (hπ : π ≠ 0) (hb : PolarBound π h T) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : h+1+min h e ≤ d) (hr : d ≤ r)
    {ψ : AddChar (Level π r) ℂ} (hψ : Primitive ψ) (a : ℕ) :
    density (reduceMatrix π r T) a = density (reduceMatrix π d T) a := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [density_level hπ hb he (hd.trans hk) hψ]
    exact ih (lowerChar_primitive hπ hψ)

end RamifiedSiegelSeries.Local

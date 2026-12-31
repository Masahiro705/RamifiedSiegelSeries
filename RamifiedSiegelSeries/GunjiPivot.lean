module

public import RamifiedSiegelSeries.QuadraticAverage
public import RamifiedSiegelSeries.DifferenceLayer

/-!
# The scalar pivot for the represented form

The normalized quadratic sums of the two lines of coefficients 1 and π
produce the character and one copy of the Gauss sum. Every additional
pair of coefficients 1 and −1 contributes the inverse cardinality of
the quotient at the effective conductor of the pivot.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset
open scoped Classical

def scalarMean {R : Type*} [CommRing R] [Fintype R] (φ : AddChar R ℂ) (x : R) : ℂ :=
  (∑ u : R, φ (x * u^2)) / (Fintype.card R : ℂ)

@[simp] theorem scalarMean_zero {R : Type*} [CommRing R] [Fintype R] (φ : AddChar R ℂ) :
    scalarMean φ 0 = 1 := by simp [scalarMean,AddChar.map_zero_eq_one]

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ} {χ : F → ℂ}
    [∀ r, Fintype (Level π r)]

namespace GunjiPivot

private def meanAt (hψ : ConductorZero π ψ) (u : O) (k : ℕ) : ℂ :=
  scalarMean (hψ.level k) (residue π k u)

private theorem mean_zero (hψ : ConductorZero π ψ) (u : O) :
    meanAt hψ u 0 = 1 := by
  have := levelZero_subsingleton π
  rw [meanAt,Subsingleton.elim (residue π 0 u) 0,scalarMean_zero]

private theorem lower (hψ : ConductorZero π ψ) (u : O) {r k : ℕ} (hk : k ≤ r) :
    scalarMean (hψ.level r) (residue π r (π^(r-k) * u)) = meanAt hψ u k := by
  induction hk with
  | refl => simp [meanAt]
  | @step m h ih =>
    unfold scalarMean
    rw [Nat.succ_sub h,pow_succ' π (m-k),mul_assoc,quadratic_average_lower]
    exact ih

variable [IsDomain O] [IsDiscreteValuationRing O]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) {u : O} (hu : IsUnit u)

include hp ht hu

private theorem mean_step (k : ℕ) :
    meanAt hψ u (k+2) = meanAt hψ u k * (Nat.card (Level π 1) : ℂ)⁻¹ := by
  rw [← div_eq_mul_inv]
  exact quadratic_average_step hp ht hψ hu k

include hχ

private theorem mean_one :
    meanAt hψ u 1 =
      rankOneGauss hψ χ (-1) * χ (algebraMap O F u) * (Nat.card (Level π 1) : ℂ)⁻¹ := by
  rw [meanAt,scalarMean,quadratic_average_one hp ht hχ hψ hu,
    ← Nat.card_eq_fintype_card,div_eq_mul_inv]

private theorem consecutive (k : ℕ) :
    meanAt hψ u (k+1) * meanAt hψ u k =
    (Nat.card (Level π 1) : ℂ)⁻¹ ^ (k+1) * χ (algebraMap O F u) * rankOneGauss hψ χ (-1) := by
  induction k with
  | zero => rw [mean_one hp ht hψ hχ hu,mean_zero]; ring
  | succ k ih =>
    rw [mean_step hp ht hψ hu, mul_comm (meanAt hψ u k * _), ← mul_assoc,
      ih,pow_succ _ (k+1)]
    ring

private theorem hyperbolic (k : ℕ) :
    meanAt hψ u k * meanAt hψ (-u) k = (Nat.card (Level π 1) : ℂ)⁻¹ ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [mean_zero,mean_zero,pow_zero,mul_one]
  | one =>
    let q : ℂ := Nat.card (Level π 1)
    let G := rankOneGauss hψ χ (-1)
    have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hg : G ^ 2 = χ (-1) * q := hχ.gauss_sq hp hψ isUnit_one.neg
    have hn : χ (-1) ^ 2 = 1 := by simpa using hχ.2.2.1 (-1) isUnit_one.neg
    rw [mean_one hp ht hψ hχ hu,mean_one hp ht hψ hχ hu.neg,map_neg,← neg_one_mul (algebraMap O F u), hχ.1,pow_one]
    calc
      _ = G^2 * χ (algebraMap O F u)^2 * χ (-1) * q⁻¹ ^ 2 := by dsimp [G,q]; ring
      _ = χ (-1)^2 * (q * q⁻¹) * q⁻¹ := by rw [hg,hχ.2.2.1 _ hu]; ring
      _ = _ := by rw [hn,mul_inv_cancel₀ hq,one_mul,one_mul]
  | more k ih _ =>
    rw [mean_step hp ht hψ hu,mean_step hp ht hψ hu.neg,mul_mul_mul_comm,ih,pow_add]
    ring

end GunjiPivot


variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

/-- A single pivot in the product of normalized quadratic averages for
the two distinguished lines and a hyperbolic summand of rank 2a. -/
theorem gunji_pivot (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ) (a : ℕ)
    (hv : (χ (algebraMap O F π))⁻¹ = (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+1))
    {r : ℕ} (x : Level π r) :
    scalarMean (hψ.level r) x * scalarMean (hψ.level r) (residue π r π * x) *
      (scalarMean (hψ.level r) x * scalarMean (hψ.level r) (-x)) ^ a =
      if x = 0 then 1 else pivotValue π χ r x * rankOneGauss hψ χ (-1) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [ite_eq_right hx]
  obtain ⟨b,rfl⟩ := residue_surjective _ _ x
  have hb : b ≠ 0 := fun h => hx (by simp [h])
  obtain ⟨j,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hp
  have hj : j < r := by
    by_contra! he
    exact hx ((residue_zero_iff _ _ _).mpr (dvd_mul_of_dvd_right (pow_dvd_pow π he) _))
  let k := r-j-1
  have hk : k+1 ≤ r := by omega
  have h1 : (u:O) * π^j = π^(r-(k+1)) * u := by rw [show r-(k+1) = j by omega,mul_comm]
  have h2 : residue π r π * residue π r (π^(r-(k+1)) * u) =
      residue π r (π^(r-k) * u) := by
    rw [← map_mul,← mul_assoc,← pow_succ',show r-(k+1)+1 = r-k by omega]
  rw [h1,h2,← map_neg,← mul_neg,GunjiPivot.lower hψ (u:O) hk,GunjiPivot.lower hψ (u:O) (show k ≤ r by omega),
    GunjiPivot.lower hψ (-(u:O)) hk,pivotValue_layer hp hχ hk u.isUnit,hv,
    GunjiPivot.consecutive hp ht hψ hχ u.isUnit,GunjiPivot.hyperbolic hp ht hψ hχ u.isUnit,
    ← pow_mul,← pow_mul,Nat.mul_comm (a+1),Nat.mul_add,pow_add]
  ring

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.SectionGauss

/-! # Rank-one descent by the first residue digit

A nonzero first digit determines the entire multiplicative weight. The
remaining digits contribute an additive orthogonality factor. The zero
digit contributes exactly the preceding level.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset
open scoped Classical

variable {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]
    {χ : F → ℂ} {ψ : AddChar F ℂ} {r : ℕ} {f : Block 1 F → ℂ}

def rankOneFinite (hψ : ConductorZero π ψ) (C : O) (f : Block 1 F → ℂ)
    (r : ℕ) [Fintype (Level π r)] : ℂ :=
  ∑ x : Level π r, sectionWeight π f r (symOne x) * hψ.level r (-residue π r C * x)

def rankOneDigit (hψ : ConductorZero π ψ) (χ : F → ℂ) (C : O)
    (r : ℕ) [Fintype (Level π 1)] : ℂ :=
  ∑ z : Level π 1, tameResidue π χ z *
    hψ.level (r+1) (-residue π (r+1) C * residue π (r+1) (Quotient.out z))

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

theorem rankOne_outer (hp : Irreducible π) (hf : RamifiedSection π 1 χ f)
    (hχ : TameQuadratic π χ) (x : Level π (r+1)) (hx : firstResidue π r x ≠ 0) :
    sectionWeight π f (r+1) (symOne x) =
      χ ((algebraMap O F π ^ (r+1))⁻¹) * f 1 * tameResidue π χ (firstResidue π r x) := by
  obtain ⟨a,rfl⟩ := residue_surjective _ _ x
  rw [firstResidue_residue] at hx ⊢
  have ha := unit_of_first_ne hp hx
  have hz : (algebraMap O F π ^ (r+1))⁻¹ * algebraMap O F a ∉ Set.range (algebraMap O F) := by
    rintro ⟨b,hb⟩
    have h0 : algebraMap O F π ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
    have he : π^(r+1) * b = a := IsFractionRing.injective O F (by
      rw [map_mul, map_pow, hb, mul_inv_cancel_left₀ (pow_ne_zero _ h0)])
    exact hp.not_isUnit (isUnit_of_dvd_unit
      ⟨π^r*b, by rw [← he, pow_succ', mul_assoc]⟩ ha)
  have he := hf.toSiegel.sectionWeight_reduce hp.ne_zero (r+1) (symOne a)
  change sectionWeight π f (r+1) (symOne (residue π (r+1) a)) =
      f (bigCell (symOne ((algebraMap O F π ^ (r+1))⁻¹ * algebraMap O F a))) at he
  rw [he, hf.one_outside hp hz, hχ.1, hχ.residue_apply hp ha, mul_right_comm]

variable [Fintype (Level π 1)] [Fintype (Level π r)] [Fintype (Level π (r+1))]

omit [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] [Fintype (Level π 1)]
  [Fintype (Level π r)] [Fintype (Level π (r+1))] in
theorem level_phase (hψ : ConductorZero π ψ) (C : O) (x : Level π r) :
    hψ.level (r+1) (-residue π (r+1) C * timesPi π r x) =
      hψ.level r (-residue π r C * x) := by
  rw [← map_neg, residue_mul_timesPi, hψ.compatible, map_neg]

omit [IsFractionRing O F] [IsDiscreteValuationRing O] in
theorem digit_factor (hψ : ConductorZero π ψ) (C : O) (χ : F → ℂ) (r : ℕ)
    [Fintype (Level π r)] [Fintype (Level π (r+1))] :
    (∑ x : Level π (r+1), tameResidue π χ (firstResidue π r x) *
      hψ.level (r+1) (-residue π (r+1) C * x)) =
      rankOneDigit hψ χ C r * ∑ y : Level π r, hψ.level r (-residue π r C * y) := by
  rw [← Equiv.sum_comp (splitLevel hψ.ne r).symm, Fintype.sum_prod_type, rankOneDigit, sum_mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  change tameResidue π χ (firstResidue π r (putDigit π r (z,y))) *
    hψ.level (r+1) (-residue π (r+1) C * putDigit π r (z,y)) = _
  rw [firstResidue_putDigit, putDigit, mul_add, AddChar.map_add_eq_mul, level_phase,
    ← mul_assoc]

theorem rankOne_step (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hf : RamifiedSection π 1 χ f) (hχ : TameQuadratic π χ) (C : O) :
    rankOneFinite hψ C f (r+1) = rankOneFinite hψ C f r +
      (χ ((algebraMap O F π ^ (r+1))⁻¹) * f 1) *
        (rankOneDigit hψ χ C r * ∑ y : Level π r, hψ.level r (-residue π r C * y)) := by
  let P := fun x => hψ.level (r+1) (-residue π (r+1) C * x)
  let W := fun x => sectionWeight π f (r+1) (symOne x)
  have hi : rankOneFinite hψ C f r =
      ∑ x, if firstResidue π r x = 0 then W x * P x else 0 := by
    unfold rankOneFinite
    refine Fintype.sum_of_injective (timesPi π r) (timesPi_injective hp.ne_zero r) _ _ ?_ ?_
    · intro x hx
      exact ite_eq_right (fun h0 => hx ((timesPi_range π r x).mp ((firstResidue_eq_zero _ _ _).mp h0)))
    · intro x
      have h0 := (firstResidue_eq_zero π r _).mpr ((timesPi_range π r _).mpr ⟨x,rfl⟩)
      rw [ite_eq_left h0]
      change _ = sectionWeight π f (r+1) (levelLift (timesPi π r) (symOne x)) *
        hψ.level (r+1) (-residue π (r+1) C * timesPi π r x)
      rw [hf.toSiegel.sectionWeight_lift hp.ne_zero, level_phase]
  rw [hi, ← digit_factor, mul_sum, ← sum_add_distrib, rankOneFinite]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : firstResidue π r x = 0
  · rw [ite_eq_left hx, hx, tameResidue_zero, zero_mul, mul_zero, add_zero]
  · rw [ite_eq_right hx, zero_add, rankOne_outer hp hf hχ x hx, mul_assoc _ (tameResidue _ _ _)]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.SectionCoefficient

/-! # The product of the two dual rank-one coefficients

The paired unramified twists have product q² at a uniformizer. Their
restrictions to units are the same nontrivial quadratic character.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]
    {χ χ' : F → ℂ} {ψ : AddChar F ℂ}

theorem TameQuadratic.map_pow (hχ : TameQuadratic π χ) (x : F) (r : ℕ) :
    χ (x^r) = χ x ^ r := by
  induction r with
  | zero => rw [pow_zero, hχ.one, pow_zero]
  | succ r ih => rw [pow_succ, hχ.1, ih, pow_succ]

theorem TameQuadratic.map_inv (hχ : TameQuadratic π χ) {x : F} (hx : x ≠ 0) :
    χ (x⁻¹) = (χ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hχ.1, inv_mul_cancel₀ hx, hχ.one]

variable [IsDomain O] [IsDiscreteValuationRing O] [Fintype (Level π 1)]

theorem rankOneGauss_eq (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (he : ∀ a : O, IsUnit a → χ' (algebraMap O F a) = χ (algebraMap O F a)) (b : O) :
    rankOneGauss hψ χ' b = rankOneGauss hψ χ b := by
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : residue π 1 (Quotient.out z) = z := Ideal.Quotient.mk_out z
  by_cases h : z = 0
  · simp [h]
  rw [tameResidue, tameResidue, he _ (unit_of_first_ne hp (hz.trans_ne h))]

/-- This cross-multiplied form also fixes the orientation of the two twists. -/
theorem rankOneCoeff_product (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hχ' : TameQuadratic π χ')
    (he : ∀ a : O, IsUnit a → χ' (algebraMap O F a) = χ (algebraMap O F a))
    (hd : χ (algebraMap O F π) * χ' (algebraMap O F π) = (Nat.card (Level π 1) : ℂ)^2)
    (h : ℕ) {b : O} (hb : IsUnit b) :
    (Nat.card (Level π 1) : ℂ) * (rankOneCoeff hψ χ h b * rankOneCoeff hψ χ' h b) = χ (-1) := by
  let q : ℂ := Nat.card (Level π 1)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have hz : (algebraMap O F π)^(h+1) ≠ 0 := pow_ne_zero _ hψ.map_ne
  rw [rankOneCoeff, rankOneCoeff, rankOneGauss_eq hp hψ he,
    hχ.map_inv hz, hχ'.map_inv hz, hχ.map_pow, hχ'.map_pow]
  trans q * q^h * q^h * ((χ (algebraMap O F π) * χ' (algebraMap O F π)) ^ (h+1))⁻¹ * rankOneGauss hψ χ b ^2
  · simp only [q, mul_pow, mul_inv]
    ring
  rw [hd, hχ.gauss_sq hp hψ hb]
  change q * q^h * q^h * ((q^2)^(h+1))⁻¹ * (χ (-1) * q) = _
  rw [pow_succ, ← pow_mul, Nat.mul_comm 2 h, pow_mul]
  field_simp

end RamifiedSiegelSeries.Local

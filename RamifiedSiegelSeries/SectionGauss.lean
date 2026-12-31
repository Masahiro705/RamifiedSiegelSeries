module

public import RamifiedSiegelSeries.SectionClassification
public import RamifiedSiegelSeries.HyperbolicPlane
public import RamifiedSiegelSeries.Conductor

/-! # The ramified quadratic character of the residue field

We extend its unit values by zero. The Gauss square is proved by
changing x to yx, including the correction at y = 0 by cancellation.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset
open scoped Classical

variable {R : Type*} [CommRing R] [Fintype R]

theorem orthogonal_scalar {ψ : AddChar R ℂ} (hp : Primitive ψ) {a : R} (ha : a ≠ 0) :
    ∑ x : R, ψ (a*x) = 0 := by
  obtain ⟨t, ht⟩ := hp a ha
  refine vanish_of_translation _ (Equiv.addLeft t) ht fun x => ?_
  change ψ (a*(t+x)) = _
  rw [mul_add, mul_comm a t, AddChar.map_add_eq_mul]

theorem quadratic_gauss_square {ψ : AddChar R ℂ} (hp : Primitive ψ)
    (hfield : ∀ y : R, y ≠ 0 → IsUnit y) (b : R) (hb : IsUnit b)
    (z : R → ℂ) (h0 : z 0 = 0) (hs : ∑ x, z x = 0)
    (hm : ∀ x y, z (x*y) = z x * z y) (hq : ∀ y, y ≠ 0 → z y ^ 2 = 1) :
    (∑ x, z x * ψ (b*x)) ^ 2 = z (-1) * (Nat.card R : ℂ) := by
  rw [sq, sum_mul_sum]
  trans ∑ y : R, ∑ x : R, z x * ψ (b*(x+1)*y)
  · refine sum_congr rfl fun y _ => ?_
    by_cases hy : y = 0
    · simp [hy, h0, hs]
    have hy' := hq y hy
    obtain ⟨u,rfl⟩ := hfield y hy
    symm
    refine Fintype.sum_equiv (Units.mulRight u) _ _ fun x => ?_
    change _ = z _ * ψ _ * (z (x*↑u) * ψ (b*(x*↑u)))
    rw [hm, show b*(x+1)*↑u = b*↑u + b*(x*↑u) by ring, AddChar.map_add_eq_mul]
    linear_combination -(z x * ψ (b*↑u) * ψ (b*(x*↑u))) * hy'
  rw [sum_comm]
  rw [sum_eq_single (-1)]
  · simp [Nat.card_eq_fintype_card, mul_comm]
  · intro x _ hx
    have he : b*(x+1) ≠ 0 := by
      intro he'
      exact hx (eq_neg_of_add_eq_zero_left (hb.mul_left_cancel (he'.trans (mul_zero _).symm)))
    rw [← mul_sum, orthogonal_scalar hp he, mul_zero]
  · simp

variable {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]
    {χ : F → ℂ} {ψ : AddChar F ℂ}

/-- A nontrivial quadratic restriction to units, trivial on 1+πO.
The value at π contains the unramified spectral parameter. -/
def TameQuadratic (π : O) (χ : F → ℂ) : Prop :=
  (∀ x y, χ (x*y) = χ x * χ y) ∧
  (∀ t : O, π ∣ t - 1 → χ (algebraMap O F t) = 1) ∧
  (∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1) ∧
  ∃ t : O, IsUnit t ∧ χ (algebraMap O F t) ≠ 1

def tameResidue (π : O) (χ : F → ℂ) (x : Level π 1) : ℂ :=
  if x = 0 then 0 else χ (algebraMap O F (Quotient.out x))

@[simp] theorem tameResidue_zero : tameResidue π χ 0 = 0 := by simp [tameResidue]

theorem TameQuadratic.one (h : TameQuadratic π χ) : χ 1 = 1 := by
  simpa using h.2.1 1 (by simp)

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem unit_of_first_ne (hp : Irreducible π) {a : O} (ha : residue π 1 a ≠ 0) :
    IsUnit a := by
  by_contra h
  have hm : a ∈ IsLocalRing.maximalIdeal O := h
  rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  exact ha ((residue_zero_iff _ _ _).mpr (by simpa using hm))

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem first_ne_of_unit (hp : Irreducible π) {a : O} (ha : IsUnit a) :
    residue π 1 a ≠ 0 := by
  intro he
  rw [residue_zero_iff, pow_one] at he
  exact hp.not_isUnit (isUnit_of_dvd_unit he ha)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem TameQuadratic.residue_apply (h : TameQuadratic π χ) (hp : Irreducible π)
    {a : O} (ha : IsUnit a) : tameResidue π χ (residue π 1 a) = χ (algebraMap O F a) := by
  obtain ⟨u,rfl⟩ := ha
  rw [tameResidue, ite_eq_right (first_ne_of_unit hp u.isUnit)]
  have hd : π ∣ Quotient.out (residue π 1 (↑u : O)) - ↑u := by
    simpa only [pow_one] using (residue_eq_iff π 1 _ _).mp
      (show residue π 1 (Quotient.out (residue π 1 (↑u : O))) = residue π 1 ↑u from
        Ideal.Quotient.mk_out (residue π 1 (↑u : O)))
  have he := h.2.1 (Quotient.out (residue π 1 (↑u : O)) * ↑u⁻¹) (by
    simpa only [sub_mul, u.mul_inv] using hd.mul_right (↑u⁻¹ : O))
  rw [map_mul, h.1] at he
  calc
    _ = _ * (χ (algebraMap O F (↑u⁻¹ : O)) * χ (algebraMap O F (↑u : O))) := by
      rw [← h.1, ← map_mul, u.inv_mul, map_one, h.one, mul_one]
    _ = _ := by rw [← mul_assoc, he, one_mul]

theorem TameQuadratic.residue_mul (h : TameQuadratic π χ) (hp : Irreducible π)
    (x y : Level π 1) : tameResidue π χ (x*y) = tameResidue π χ x * tameResidue π χ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨a,rfl⟩ := residue_surjective _ _ x
  obtain ⟨b,rfl⟩ := residue_surjective _ _ y
  have ha := unit_of_first_ne hp hx
  have hb := unit_of_first_ne hp hy
  rw [← map_mul, h.residue_apply hp (ha.mul hb), map_mul, h.1, h.residue_apply hp ha,
    h.residue_apply hp hb]

theorem TameQuadratic.residue_sum [Fintype (Level π 1)]
    (h : TameQuadratic π χ) (hp : Irreducible π) :
    ∑ x, tameResidue π χ x = 0 := by
  obtain ⟨t,hu,ht⟩ := h.2.2.2
  obtain ⟨u,rfl⟩ := hu
  refine vanish_of_translation _ (Units.mulLeft (Units.map (residue π 1).toMonoidHom u)) ht
    fun x => ?_
  change tameResidue π χ (residue π 1 ↑u * x) = _
  rw [h.residue_mul hp, h.residue_apply hp u.isUnit]

variable [Fintype (Level π 1)]

def rankOneGauss (hψ : ConductorZero π ψ) (χ : F → ℂ) (b : O) : ℂ :=
  ∑ x, tameResidue π χ x * hψ.level 1 (-residue π 1 b * x)

theorem TameQuadratic.gauss_sq (h : TameQuadratic π χ) (hp : Irreducible π)
    (hψ : ConductorZero π ψ) {b : O} (hb : IsUnit b) :
    rankOneGauss hψ χ b ^ 2 = χ (-1) * (Nat.card (Level π 1) : ℂ) := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have hf (y : Level π 1) (hy : y ≠ 0) : IsUnit y := by
    obtain ⟨a,rfl⟩ := residue_surjective _ _ y
    exact (unit_of_first_ne hp hy).map _
  have hq (y : Level π 1) (hy : y ≠ 0) : tameResidue π χ y ^2 = 1 := by
    obtain ⟨a,rfl⟩ := residue_surjective _ _ y
    have ha := unit_of_first_ne hp hy
    rw [h.residue_apply hp ha, h.2.2.1 a ha]
  rw [rankOneGauss, quadratic_gauss_square (hψ.primitive hm 0) hf _
    (hb.map (residue π 1)).neg _ tameResidue_zero (h.residue_sum hp) (h.residue_mul hp) hq]
  have he := h.residue_apply hp (isUnit_one (M := O)).neg
  simp only [map_neg, map_one] at he
  rw [he]

end RamifiedSiegelSeries.Local

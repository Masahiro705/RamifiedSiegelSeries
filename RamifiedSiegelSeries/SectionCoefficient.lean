module

public import RamifiedSiegelSeries.SectionDigits

/-! # Rank-one coefficient at arbitrary valuation

For C = π^h b with b a unit exactly one shell, that of denominator
π^(h+1), contributes to the term proportional to f(1). This calculation
does not assume convergence or a bound on the complex parameter. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset
open scoped Classical
variable {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]
    {χ : F → ℂ} {ψ : AddChar F ℂ} {r h : ℕ} {f : Block 1 F → ℂ} {b : O}

def rankOneCoeff [Fintype (Level π 1)] (hψ : ConductorZero π ψ)
    (χ : F → ℂ) (h : ℕ) (b : O) : ℂ :=
  (Nat.card (Level π 1) : ℂ)^h * χ ((algebraMap O F π ^ (h+1))⁻¹) * rankOneGauss hψ χ b

theorem rankOneDigit_hit [Fintype (Level π 1)] (hψ : ConductorZero π ψ)
    (χ : F → ℂ) (b : O) (h : ℕ) :
    rankOneDigit hψ χ (π^h*b) h = rankOneGauss hψ χ b := by
  refine sum_congr rfl fun z _ => ?_
  have he : residue π 1 (Quotient.out z) = z := Ideal.Quotient.mk_out z
  apply congrArg (fun x : ℂ => tameResidue π χ z * x)
  rw [← map_neg, ← map_mul, hψ.level_apply]
  conv_rhs => rw [← he, ← map_neg, ← map_mul, hψ.level_apply, pow_one (algebraMap O F π)]
  simp only [map_mul, map_neg, map_pow, pow_succ, mul_inv_rev]
  field_simp [hψ.map_ne]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

omit [IsDiscreteValuationRing O] in
theorem rankOneFinite_zero [Fintype (Level π 0)] (hp : Irreducible π)
    (hψ : ConductorZero π ψ) (hf : RamifiedSection π 1 χ f) (C : O) :
    rankOneFinite hψ C f 0 = f (bigCell (symOne 0)) := by
  let _ := levelZero_subsingleton π
  rw [rankOneFinite, sum_eq_single (0 : Level π 0)]
  · rw [mul_zero, AddChar.map_zero_eq_one, mul_one]
    have he := hf.toSiegel.sectionWeight_reduce hp.ne_zero 0 (symOne 0)
    have hz : reduceSym π 0 (symOne 0) = symOne 0 := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      exact Subsingleton.elim _ _
    have h0 : fractionSym F π 0 (symOne 0) = symOne 0 := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      rw [fractionSym_apply, symOne_apply, map_zero, mul_zero, symOne_apply]
    rw [hz, h0] at he
    exact he
  · exact fun x _ hx => (hx (Subsingleton.elim _ _)).elim
  · simp

omit [IsFractionRing O F] [IsDiscreteValuationRing O] in
theorem unit_pow_nonzero (hp : Irreducible π) (hb : IsUnit b) (hr : h < r) :
    residue π r (π^h*b) ≠ 0 := by
  intro he
  obtain ⟨a,ha⟩ := (residue_zero_iff _ _ _).mp he
  have h1 : π^h * π ∣ π^r := pow_succ π h ▸ pow_dvd_pow π hr
  obtain ⟨d,hd⟩ := h1
  have he' : b = π * (d*a) := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) (by
    rw [ha, hd, mul_assoc, mul_assoc])
  exact hp.not_isUnit (isUnit_of_dvd_unit ⟨_,he'⟩ hb)

variable [∀ m, Fintype (Level π m)]

theorem rankOneFinite_formula (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hf : RamifiedSection π 1 χ f) (hχ : TameQuadratic π χ) (hb : IsUnit b)
    (h r : ℕ) :
    rankOneFinite hψ (π^h*b) f r =
      f (bigCell (symOne 0)) + if r ≤ h then 0 else rankOneCoeff hψ χ h b * f 1 := by
  induction r with
  | zero => rw [rankOneFinite_zero hp hψ hf, ite_eq_left (Nat.zero_le h), add_zero]
  | succ r ih =>
    rw [rankOne_step hp hψ hf hχ, ih]
    rcases lt_trichotomy r h with hr|rfl|hr
    · have hd : residue π (r+1) (π^h*b) = 0 :=
        (residue_zero_iff _ _ _).mpr ((pow_dvd_pow _ hr).mul_right _)
      simp only [rankOneDigit, hd, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one,
        hχ.residue_sum hp, mul_zero, add_zero, ite_eq_left hr.le, ite_eq_left (show r+1 ≤ h from hr)]
    · have hd : residue π r (π^r*b) = 0 :=
        (residue_zero_iff _ _ _).mpr (dvd_mul_right _ _)
      rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self r), add_zero,
        rankOneDigit_hit, rankOneCoeff]
      simp only [hd, neg_zero, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ,
        nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, level_card hp.ne_zero r, Nat.cast_pow]
      ring
    · have hv : ∑ y : Level π r, hψ.level r (-residue π r (π^h*b) * y) = 0 := by
        obtain _|r := r
        · omega
        have hm : (Ideal.span {π}).IsMaximal :=
          hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
        exact orthogonal_scalar (hψ.primitive hm r) (neg_ne_zero.mpr (unit_pow_nonzero hp hb hr))
      rw [hv, mul_zero, mul_zero, add_zero, ite_eq_right hr.not_ge,
        ite_eq_right (by omega : ¬ r+1 ≤ h)]

end RamifiedSiegelSeries.Local

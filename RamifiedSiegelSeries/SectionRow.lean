module

public import RamifiedSiegelSeries.SectionOne

/-! # The two charts of a nonzero bottom row and the ramified action

The values at the identity and the long Weyl element are free parameters.
For right level covariance, the unit factor changes from A to D on the
first chart. Quadraticity on integral units is what permits this change.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open scoped Classical

variable {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]
    {χ : F → ℂ}

/-- Value of the section with prescribed values a at 1 and b at w,
computed on a bottom row (x,y). -/
def rankOneRow (O : Type*) [CommRing O] [Algebra O F] (χ : F → ℂ) (a b : ℂ) (x y : F) : ℂ :=
  if ∃ t : O, y = x * algebraMap O F t then χ x * b else χ y * a

theorem rankOneRow_left (O : Type*) [CommRing O] [Algebra O F]
    (hm : ∀ x y, χ (x*y) = χ x * χ y) (a b : ℂ) (x y z : F) (hz : z ≠ 0) :
    rankOneRow O χ a b (z*x) (z*y) = χ z * rankOneRow O χ a b x y := by
  simp only [rankOneRow, mul_assoc, mul_right_inj' hz, hm]
  split <;> rfl

theorem rankOneRow_integral (a b : ℂ) (x y : F) (t : O)
    (he : y = x * algebraMap O F t) :
    rankOneRow O χ a b x y = χ x * b := ite_eq_left ⟨t,he⟩

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem rankOneRow_deep (hp : Irreducible π) (a b : ℂ) (x y : F)
    (hy : y ≠ 0) (t : O) (ht : π ∣ t) (he : x = y * algebraMap O F t) :
    rankOneRow O χ a b x y = χ y * a := by
  apply ite_eq_right
  rintro ⟨s,hs⟩
  rw [he, mul_assoc, ← map_mul] at hs
  have he' : 1 = t*s := IsFractionRing.injective O F (by
    rw [map_one]
    exact mul_left_cancel₀ hy ((mul_one _).trans hs))
  exact hp.not_isUnit (isUnit_of_dvd_one (he' ▸ ht.mul_right s))

theorem rankOneRow_charts (hp : Irreducible π) (x y : F)
    (h : ¬ ∃ t : O, y = x * algebraMap O F t) :
    y ≠ 0 ∧ ∃ t : O, π ∣ t ∧ x = y * algebraMap O F t := by
  have hy : y ≠ 0 := fun e => h ⟨0, by simp [e]⟩
  refine ⟨hy, ?_⟩
  by_cases hx : x = 0
  · exact ⟨0,dvd_zero _,by simp [hx]⟩
  have hi : y/x ∉ Set.range (algebraMap O F) := by
    rintro ⟨t,ht⟩
    exact h ⟨t, by rw [ht, mul_div_cancel₀ _ hx]⟩
  obtain ⟨t,ht,he⟩ := inv_in_maximal hp hi
  exact ⟨t,ht,by rw [he, inv_div, mul_div_cancel₀ _ hy]⟩

omit [IsFractionRing O F] in
theorem rankOne_unit_pair (hp : Irreducible π)
    (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (hn : ∀ t : O, π ∣ t - 1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (u v : O) (huv : π ∣ u*v - 1) :
    IsUnit u ∧ IsUnit v ∧ χ (algebraMap O F u) = χ (algebraMap O F v) := by
  have huv' : IsUnit (u*v) :=
    (IsLocalRing.isUnit_or_isUnit_of_add_one
      (show u*v + -(u*v - 1) = 1 by rw [← sub_eq_add_neg, sub_sub_cancel])).resolve_right
      (fun hu => hp.not_isUnit (isUnit_of_dvd_unit (dvd_neg.mpr huv) hu))
  have hv : IsUnit v := isUnit_of_dvd_unit (dvd_mul_left _ _) huv'
  refine ⟨isUnit_of_dvd_unit (dvd_mul_right _ _) huv', hv, ?_⟩
  have he := hn _ huv
  rw [map_mul, hm] at he
  calc
    _ = χ (algebraMap O F u) * (χ (algebraMap O F v))^2 := by rw [hq _ hv, mul_one]
    _ = _ := by rw [sq, ← mul_assoc, he, one_mul]

theorem rankOneRow_right (hp : Irreducible π)
    (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (hn : ∀ t : O, π ∣ t - 1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (a b : ℂ) (x y : F) (A B C D : O) (he : A*D-C*B=1) (hd : π ∣ C) :
    rankOneRow O χ a b (x * algebraMap O F A + y * algebraMap O F C)
      (x * algebraMap O F B + y * algebraMap O F D) =
      χ (algebraMap O F D) * rankOneRow O χ a b x y := by
  by_cases h : ∃ t : O, y = x * algebraMap O F t
  · obtain ⟨t,ht⟩ := h
    have hu : π ∣ (A+t*C)*D - 1 := by
      rw [show (A+t*C)*D - 1 = C*(B+t*D) by rw [← he]; ring]
      exact hd.mul_right _
    obtain ⟨⟨u,hu⟩,_,hχ⟩ := rankOne_unit_pair hp hm hn hq _ _ hu
    rw [rankOneRow_integral a b x y t ht, ht,
      show x * algebraMap O F A + x * algebraMap O F t * algebraMap O F C =
        x * algebraMap O F (A+t*C) by rw [map_add, map_mul, mul_add, mul_assoc],
      show x * algebraMap O F B + x * algebraMap O F t * algebraMap O F D =
        x * algebraMap O F (B+t*D) by rw [map_add, map_mul, mul_add, mul_assoc]]
    rw [rankOneRow_integral a b _ _ (↑u⁻¹ * (B+t*D)) (by
      rw [mul_assoc, ← map_mul, ← hu, Units.mul_inv_cancel_left]), hm, hχ]
    ring
  · obtain ⟨hy,t,ht,he'⟩ := rankOneRow_charts hp x y h
    have hv : π ∣ (t*B+D)*A - 1 := by
      rw [show (t*B+D)*A - 1 = (t*A+C)*B by rw [← he]; ring]
      exact (dvd_add (ht.mul_right A) hd).mul_right _
    obtain ⟨⟨v,hv⟩,_,hχ⟩ := rankOne_unit_pair hp hm hn hq _ _ hv
    have had : π ∣ A*D - 1 := by
      rw [← he, sub_sub_cancel]
      exact hd.mul_right _
    have hχ' := (rankOne_unit_pair hp hm hn hq _ _ had).2.2
    have hy' : y * algebraMap O F (t*B+D) ≠ 0 := by
      rw [← hv]
      exact mul_ne_zero hy (v.isUnit.map (algebraMap O F)).ne_zero
    rw [rankOneRow_deep hp a b x y hy t ht he', he',
      show y * algebraMap O F t * algebraMap O F A + y * algebraMap O F C =
        y * algebraMap O F (t*A+C) by rw [map_add, map_mul, mul_add, mul_assoc],
      show y * algebraMap O F t * algebraMap O F B + y * algebraMap O F D =
        y * algebraMap O F (t*B+D) by rw [map_add, map_mul, mul_add, mul_assoc]]
    rw [rankOneRow_deep hp a b _ _ hy' (↑v⁻¹ * (t*A+C))
        ((dvd_add (ht.mul_right A) hd).mul_left _) (by
          rw [mul_assoc, ← map_mul, ← hv, Units.mul_inv_cancel_left]), hm, hχ, hχ']
    ring

end RamifiedSiegelSeries.Local

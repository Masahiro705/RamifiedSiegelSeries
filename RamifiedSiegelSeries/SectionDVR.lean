module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # The two charts of the projective line over a discrete valuation ring -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
variable {O : Type*} [CommRing O] [IsDomain O] {π : O}
    {F : Type*} [Field F] [Algebra O F] [IsFractionRing O F]

theorem integral_or_inv_integral (O : Type*) [CommRing O] [IsDomain O] [ValuationRing O]
    [Algebra O F] [IsFractionRing O F] (x : F) :
    x ∈ Set.range (algebraMap O F) ∨ x⁻¹ ∈ Set.range (algebraMap O F) := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective O x
  have hb' : algebraMap O F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr (nonZeroDivisors.ne_zero hb)
  obtain ⟨d, hd|hd⟩ := ValuationRing.cond a b
  · have ha : algebraMap O F a ≠ 0 := by
      rw [← hd, map_mul] at hb'
      exact left_ne_zero_of_mul hb'
    right
    refine ⟨d, ?_⟩
    rw [inv_div, ← hd, map_mul, mul_div_cancel_left₀ _ ha]
  · left
    refine ⟨d, ?_⟩
    rw [← hd, map_mul, mul_div_cancel_left₀ _ hb']

variable [IsDiscreteValuationRing O]

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem inv_integral_of_unit (F : Type*) [Field F] [Algebra O F] {a : O} (ha : IsUnit a) :
    (algebraMap O F a)⁻¹ ∈ Set.range (algebraMap O F) := by
  obtain ⟨u,rfl⟩ := ha
  exact ⟨↑u⁻¹, map_units_inv _ _⟩

theorem inv_in_maximal (hp : Irreducible π) {x : F} (hx : x ∉ Set.range (algebraMap O F)) :
    ∃ a : O, π ∣ a ∧ algebraMap O F a = x⁻¹ := by
  obtain ⟨a,ha⟩ := (integral_or_inv_integral O x).resolve_left hx
  refine ⟨a, ?_, ha⟩
  rw [← Ideal.mem_span_singleton, ← hp.maximalIdeal_eq]
  intro hu
  have hw := inv_integral_of_unit F (show IsUnit a from hu)
  rw [ha, inv_inv] at hw
  exact hx hw

theorem inv_of_not_in_maximal (hp : Irreducible π) {x : F}
    (hx : x ∉ Set.range (fun a : O => algebraMap O F (π*a))) :
    x ≠ 0 ∧ x⁻¹ ∈ Set.range (algebraMap O F) := by
  refine ⟨fun h => hx ⟨0, by simp [h]⟩, ?_⟩
  rcases integral_or_inv_integral O x with ⟨a,rfl⟩ | hi
  · apply inv_integral_of_unit
    by_contra h
    have hd : a ∈ IsLocalRing.maximalIdeal O := h
    rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hd
    obtain ⟨d, rfl⟩ := hd
    exact hx ⟨d,rfl⟩
  · exact hi

end RamifiedSiegelSeries.Local

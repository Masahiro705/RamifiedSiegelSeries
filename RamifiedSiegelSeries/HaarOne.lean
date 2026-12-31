module

public import RamifiedSiegelSeries.HaarIndex
public import RamifiedSiegelSeries.SectionOne
public import RamifiedSiegelSeries.StandardOperator
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The standard intertwining integral in rank one

The two regions on which the integrand is constant are O and πO.
On their complements a single unit on which the character is nontrivial
annihilates the integral. All formulas use the measure of O equal to one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open MeasureTheory
open scoped ENNReal Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
  {χ : F → ℂ} {f : Block 1 F → ℂ}

theorem one_exact_denominator [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
    (hp : Irreducible π) {x : F} (hx : x ∉ Set.range (algebraMap O F)) :
    ∃ r : ℕ, ∃ u : Oˣ, algebraMap O F (u : O) = algebraMap O F π ^ r * x := by
  obtain ⟨a,_,ha⟩ := inv_in_maximal hp hx
  have hx' : x ≠ 0 := fun h => hx ⟨0, by rw [map_zero, h]⟩
  have ha' : a ≠ 0 := fun h => inv_ne_zero hx' (ha.symm.trans (by rw [h, map_zero]))
  obtain ⟨r, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha' hp
  refine ⟨r, u, ?_⟩
  rw [← map_pow, ← hu, map_mul, ha, mul_comm _ (algebraMap O F (u : O)),
    mul_assoc, inv_mul_cancel₀ hx', mul_one]

theorem coordinate_symOne (y : Sym2 (Fin 1) → F) :
    (symEntryEquiv 1 F).symm y = symOne (coordOne y) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change y s(i,j) = y s(0,0)
  rw [Subsingleton.elim s(i,j) s(0,0)]

theorem mem_maximal_unit (u : Oˣ) (π : O) (y : F) :
    algebraMap O F (u : O) * y ∈ Set.range (fun a : O => algebraMap O F (π*a)) ↔
    y ∈ Set.range (fun a : O => algebraMap O F (π*a)) := by
  constructor
  · rintro ⟨b,hb⟩
    change algebraMap O F (π*b) = _ at hb
    refine ⟨↑u⁻¹ * b, ?_⟩
    change algebraMap O F (π*(↑u⁻¹*b)) = y
    rw [mul_left_comm, map_mul, hb, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨b,rfl⟩
    refine ⟨↑u * b, ?_⟩
    change algebraMap O F (π*(↑u*b)) = _ * algebraMap O F (π*b)
    rw [mul_left_comm, map_mul]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin 1) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]

theorem integral_one_twist (hl : MeasurableSet (haarLattice O F 1))
    (hv : μ (haarLattice O F 1) = 1) (hχ : ∀ x y, χ (x*y) = χ x * χ y)
    (hru : ∃ u : Oˣ, χ (algebraMap O F (u : O)) ≠ 1)
    {s : Set (Sym2 (Fin 1) → F)} (hs : MeasurableSet s) (hfin : μ s ≠ ⊤)
    (hsu : ∀ (u : Oˣ) y, (fun i => algebraMap O F (u : O) * y i) ∈ s ↔ y ∈ s)
    {g : (Sym2 (Fin 1) → F) → ℂ} (hi : Integrable g μ)
    {a b : ℂ} (hg : ∀ y, g y = if y ∈ s then a else χ (coordOne y) * b) :
    (∫ y, g y ∂μ) = μ.real s • a := by
  obtain ⟨u,hu⟩ := hru
  have hi' : Integrable (s.indicator fun _ => a) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hfin eNorm_ne_top)
  have hz : (∫ y, g y - s.indicator (fun _ => a) y ∂μ) = 0 := by
    refine unit_twist_vanish hl hv u hu _ fun y => ?_
    simp only [hg, Set.indicator, hsu, coordOne, hχ]
    split <;> ring
  rw [integral_sub hi hi', integral_indicator_const _ hs, sub_eq_zero] at hz
  exact hz

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

namespace RamifiedSection

theorem intertwiner_one (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : ∀ x y, χ (x*y) = χ x * χ y) (hru : ∃ u : Oˣ, χ (algebraMap O F (u : O)) ≠ 1)
    (hi : Integrable (intertwiningKernel f 1) μ) :
    intertwiner μ f 1 = f (bigCell (symOne 0)) := by
  have hsu (u : Oˣ) (y : Sym2 (Fin 1) → F) :
      (fun i => algebraMap O F (u : O) * y i) ∈ haarLattice O F 1 ↔ y ∈ haarLattice O F 1 := by
    rw [mem_haarLattice_one, mem_haarLattice_one]
    exact mem_integral_unit u (coordOne y)
  have hh (y : Sym2 (Fin 1) → F) : intertwiningKernel f 1 y =
      if y ∈ haarLattice O F 1 then f (bigCell (symOne 0)) else χ (coordOne y) * f 1 := by
    simp only [intertwiningKernel, Matrix.mul_one, coordinate_symOne, mem_haarLattice_one]
    exact hf.one_cell hp _
  rw [intertwiner, integral_one_twist hl hv hχ hru hl (hv.trans_ne ENNReal.one_ne_top) hsu hi hh,
    Measure.real, hv, ENNReal.toReal_one, one_smul]

theorem intertwiner_w [Finite (Level π 1)] (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : ∀ x y, χ (x*y) = χ x * χ y) (hru : ∃ u : Oˣ, χ (algebraMap O F (u : O)) ≠ 1)
    (hi : Integrable (intertwiningKernel f (bigCell (symOne 0))) μ) :
    intertwiner μ f (bigCell (symOne 0)) = χ (-1) / (Nat.card (Level π 1) : ℂ) * f 1 := by
  have hι := IsFractionRing.injective O F
  have hp' : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ hι).mpr hp.ne_zero
  have hs : MeasurableSet (piLattice F π) := by
    rw [piLattice_eq hp']
    exact hl.preimage (dilate _ _).measurable
  have hvol := piLattice_volume hι hp.ne_zero hl hv
  have hfin : μ (piLattice F π) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.card_pos.ne')
  have hsu (u : Oˣ) (y : Sym2 (Fin 1) → F) :
      (fun i => algebraMap O F (u : O) * y i) ∈ piLattice F π ↔ y ∈ piLattice F π :=
    mem_maximal_unit u π (coordOne y)
  have hh (y : Sym2 (Fin 1) → F) : intertwiningKernel f (bigCell (symOne 0)) y =
      if y ∈ piLattice F π then χ (-1) * f 1 else χ (coordOne y) * f (bigCell (symOne 0)) := by
    rw [intertwiningKernel, coordinate_symOne]
    exact hf.one_product hp _
  rw [intertwiner, integral_one_twist hl hv hχ hru hs hfin hsu hi hh, Measure.real, hvol,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_eq_mul_inv]
  ring

end RamifiedSection
end RamifiedSiegelSeries.Local

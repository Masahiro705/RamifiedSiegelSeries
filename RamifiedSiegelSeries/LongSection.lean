module

public import RamifiedSiegelSeries.LongLevel
public import RamifiedSiegelSeries.LongCell

/-!
# A normalized ramified standard section in arbitrary degree

The inducing parameter is assumed multiplicative and quadratic on units,
with conductor at most one. No choice of representatives in a double
coset enters the definition.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ}

theorem longSection_ramified [IsLocalRing O] (n : ℕ) (hnu : ¬IsUnit π)
    (hm : UnitParameter O χ)
    (htr : ∀ a : O, π ∣ a-1 → χ (algebraMap O F a) = 1)
    (hq : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1) :
    RamifiedSection π 1 χ (n := n) (longSection O χ) := by
  refine ⟨fun a ha => htr _ (by simpa only [pow_one] using ha), longSection_left hm, ?_⟩
  intro a b c d hk hc
  exact longSection_right hnu hm htr hq hk (fun i j => by simpa only [pow_one] using hc i j)

theorem longSection_weyl (O : Type*) [CommRing O] [Algebra O F] (h1 : χ 1 = 1) (n : ℕ) :
    longSection O χ ((weyl O (Fin.last n)).map (algebraMap O F)) = 1 := by
  have h : LongRow O ((weyl O (Fin.last n)).map (algebraMap O F)) := by
    have hmem : weyl O (Fin.last n) ∈ symplecticGroup (Fin n) O := by
      simp [long_weyl, SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨SymplecticGroup.map_mem hmem _, ?_, 0, ?_⟩ <;> simp [long_weyl, fromBlocks_map]
  rw [longSection, ite_eq_left h]
  simp [long_weyl, fromBlocks_map, h1]

theorem longSection_standard [IsLocalRing O] [IsFractionRing O F] (n : ℕ) (hnu : ¬IsUnit π)
    (hm : UnitParameter O χ)
    (htr : ∀ a : O, π ∣ a-1 → χ (algebraMap O F a) = 1)
    (hq : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1) :
    StandardSection π χ (Fin.last n) (longSection O χ) := by
  have hf := longSection_ramified n hnu hm htr hq
  refine ⟨hf, longSection_weyl _ hf.char_one _, fun g hg => ?_⟩
  by_cases h : LongRow O g
  · exact h.support _ (IsFractionRing.injective O F)
  · exact (hg (ite_eq_right h)).elim

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.DegreeStep


@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Polynomial
open scoped Classical

variable {m n h c : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)]

namespace Sharp
/-- A polynomial representative together with a specified coefficient at a bound. -/
def Marked (hψ : ConductorZero π ψ) (ω : F → ℂ) (A : Fin n → ℕ) (α : Fin n → O)
    (h : ℕ) (t : Fin (n+1)) (D : ℕ) (c : ℂ) : Prop :=
  ∃ P : ℂ[X], P.natDegree ≤ D ∧ P.coeff D = c ∧
    ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
      (∀ u : O, IsUnit u → χ (algebraMap O F u) = ω (algebraMap O F u)) →
      StandardSection π χ t f →
      periodSum hψ (diagonal (diagonalData π A α)) f (h+1) = P.eval (χ (algebraMap O F π))⁻¹

end Sharp
end RamifiedSiegelSeries.Local

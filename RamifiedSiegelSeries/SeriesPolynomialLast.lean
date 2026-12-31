module

public import RamifiedSiegelSeries.SeriesPolynomialTwist
public import RamifiedSiegelSeries.LongSeries
public import RamifiedSiegelSeries.WeylSection

/-!
# Normalization at the last index

By uniqueness of normalized standard sections,
the entry corresponding to the long Weyl element is identically one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Filter

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ} [IsLocalRing O] [IsFractionRing O F]
    {χ : F → ℂ} {f : Block n F → ℂ} [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}

theorem ramifiedSeries_last (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hp : Irreducible π)
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ)
    (hf : StandardSection π χ (Fin.last n) f) (T : Matrix (Fin n) (Fin n) O) :
    ramifiedSeries μ ψ T f = 1 := by
  have hg := longSection_standard n hp.not_isUnit hχ.unitParameter hχ.2.1 hχ.2.2.1
  rw [hf.unique hg, longSection_ramifiedSeries hl hv hχ.one hψ]

theorem stableSeries_last (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hp : Irreducible π)
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ)
    (hf : StandardSection π χ (Fin.last n) f) (T : Matrix (Fin n) (Fin n) O) :
    stableSeries π μ ψ T f = 1 := by
  have hg := longSection_standard n hp.not_isUnit hχ.unitParameter hχ.2.1 hχ.2.2.1
  simp_rw [hf.unique hg, stableSeries, longSection_truncatedSeries hl hv hχ.one hψ T]
  exact tendsto_const_nhds.limUnder_eq

end RamifiedSiegelSeries.Local

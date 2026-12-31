module

public import RamifiedSiegelSeries.HaarOperator
public import RamifiedSiegelSeries.IntegralEquation

/-!
# The stable local functional equation over a DVR

Both sides are defined by the limits of Haar integrals on increasing
fractional lattices. Each limit is attained after finitely many steps.
Only the standard intertwiner requires absolute convergence on the
specified translates. There is no hypothesis on any Fourier coefficient.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Filter
open scoped Topology

variable {n d c h e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {ψ : AddChar F ℂ}
    {C : Matrix (Fin n) (Fin n) O} [MeasurableSpace F]
    {μ : Measure (Sym2 (Fin n) → F)}

/-- Stable Jacquet integral. In the theorems below this sequence is eventually constant. -/
def stableSeries (π : O) (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (f : Block n F → ℂ) : ℂ :=
  limUnder atTop (fun r : ℕ => truncatedSeries π r μ ψ C f)

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
    [μ.IsAddLeftInvariant]

theorem truncatedSeries_stable [MeasurableAdd F]
    [∀ k, Fintype (Level π k)] [∀ k, DecidableEq (Level π k)]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hc : 0 < c) (hf : CellLaws π c f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) :
    truncatedSeries π d μ ψ C f = truncatedSeries π (cutoff h c e) μ ψ C f := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  rw [truncatedSeries_eq hl hv hψ C hf.1, truncatedSeries_eq hl hv hψ C hf.1]
  exact weightedSum_stable hp.ne_zero hb he hψ.level (sectionWeight π f)
    (fun k _ => hψ.primitive hm k) (fun _ _ => hf.sectionWeight_invariant hp.ne_zero hp.not_isUnit hc _)
    hψ.compatible (hf.sectionWeight_lift hp.ne_zero) hd

variable [Finite (Level π 1)]

theorem eventually_stableSeries [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hc : 0 < c) (hf : CellLaws π c f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e) :
    ∀ d, cutoff h c e ≤ d → truncatedSeries π d μ ψ C f = stableSeries π μ ψ C f := by
  classical
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ : ∀ k, DecidableEq (Level π k) := fun _ => Classical.typeDecidableEq _
  have H := fun {d : ℕ} (hd : cutoff h c e ≤ d) =>
    truncatedSeries_stable hl hv hp hψ hc hf hb he hd
  have ht : Tendsto (fun r => truncatedSeries π r μ ψ C f) atTop
      (𝓝 (truncatedSeries π (cutoff h c e) μ ψ C f)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun _ hd => (H hd).symm)
  exact fun _ hd => (H hd).trans ht.limUnder_eq.symm

omit [μ.IsAddLeftInvariant] in
theorem stableSeries_eq_integral [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hp : Irreducible π)
    (hi : Integrable (siegelIntegrand ψ C (fun X => f (bigCell X))) μ) :
    stableSeries π μ ψ C f = ramifiedSeries μ ψ C f := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  exact (tendsto_integral_haarBall (IsFractionRing.injective O F) hp.ne_zero hl
    (denominator_of_dvr F hp) hi).limUnder_eq

variable [MeasurableAdd₂ F] [MeasurableNeg F] [MeasurableMul₂ F]

theorem intertwiner_cellLaws
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hf : IsSiegelSection π c χ f) : CellLaws π c (intertwiner μ f) := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  exact ⟨intertwiner_periodic μ hf.mul_unipotent, intertwiner_congruence hl hv hf⟩

variable [MeasurableSingletonClass F]

/-- The standard operator acts by a single local coefficient on the
nondegenerate Fourier functional, for arbitrary degree and section. -/
theorem stable_functional_equation (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hc : 0 < c)
    (hf : RamifiedSection π c χ f) (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) (hi : ConvergesAt π d μ f) :
    stableSeries π μ ψ C (intertwiner μ f) =
      gammaIntegral π d μ ψ C χ * stableSeries π μ ψ C f := by
  classical
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ : ∀ k, DecidableEq (Level π k) := fun _ => Classical.typeDecidableEq _
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  rw [← eventually_stableSeries hl hv hp hψ hc hf.toSiegel.cellLaws hb he d hd,
    ← eventually_stableSeries hl hv hp hψ hc (intertwiner_cellLaws hl hv hp hf.toSiegel) hb he d hd]
  exact truncated_functional_equation ν hl hv (denominator_of_dvr F hp) hψ hm hp.not_isUnit
    hc hf hb he hd hi

/-- On the side of absolute convergence the input equals its usual
full Haar integral. The reflected side is kept as a stable integral. -/
theorem ramified_functional_equation (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hc : 0 < c)
    (hf : RamifiedSection π c χ f) (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) (hi : ConvergesAt π d μ f)
    (ha : Integrable (siegelIntegrand ψ C (fun X => f (bigCell X))) μ) :
    stableSeries π μ ψ C (intertwiner μ f) =
      gammaIntegral π d μ ψ C χ * ramifiedSeries μ ψ C f := by
  rw [stable_functional_equation ν hl hv hp hψ hc hf hb he hd hi,
    stableSeries_eq_integral hl hp ha]

end RamifiedSiegelSeries.Local

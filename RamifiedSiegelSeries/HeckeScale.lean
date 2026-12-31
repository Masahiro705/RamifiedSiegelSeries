module

public import RamifiedSiegelSeries.HeckeCell
public import RamifiedSiegelSeries.HaarDilation
public import RamifiedSiegelSeries.HaarShell

/-!
# Convergence of the Hecke averages

Scaling the open-cell coordinates by π introduces one residue-field
factor per independent entry. The balls of even denominator exponent
exhaust the full space, so their sums converge to the scaled integral.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Filter
open scoped Topology Classical

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    [IsDomain O] [IsFractionRing O F] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]
    {f : Block n F → ℂ}

omit [IsDomain O] [IsFractionRing O F] [MeasurableAdd₂ F] in
theorem dilate_lattice_pi
    (h : algebraMap O F π ≠ 0) :
    dilate (Sym2 (Fin n)) h ⁻¹' haarLattice O F n = haarBall F π 1 n := by
  ext x
  change (∀ i, ∃ a : O, algebraMap O F a = algebraMap O F π * x i) ↔
    (∀ i, ∃ a : O, algebraMap O F a = algebraMap O F π ^ 1 * x i)
  rw [pow_one]

variable [IsDiscreteValuationRing O] [∀ r, Fintype (Level π r)]

theorem K1Invariant.tendsto_cells (hf : K1Invariant π f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hi : Integrable (fun y => f (bigCell ((symEntryEquiv n F).symm y))) μ) :
    Tendsto (fun k : ℕ => ∑ A : Sym n (Level π (k*2)), cellValue π f (k*2) A) atTop
      (𝓝 ((Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2) *
        ∫ y, f (bigCell ((symEntryEquiv n F).symm y)) ∂μ)) := by
  have hι := IsFractionRing.injective O F
  have hp' := (map_ne_zero_iff _ hι).mpr hp.ne_zero
  let g := fun y => f (bigCell ((symEntryEquiv n F).symm y))
  let d := dilate (Sym2 (Fin n)) hp'
  have hd : Integrable (g ∘ d) μ := by
    apply (integrable_map_equiv d g).mp
    rw [map_dilate hl hv, dilate_lattice_pi hp', haarBall_volume hι hp.ne_zero hl hv]
    exact hi.smul_measure (ENNReal.natCast_ne_top _)
  have he : (∫ y, (g ∘ d) y ∂μ) =
      (Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2) * ∫ y, g y ∂μ := by
    change (∫ y, g (dilate _ hp' y) ∂μ) = _
    rw [integral_dilate hl hv, dilate_lattice_pi hp', Measure.real, haarBall_volume hι hp.ne_zero hl hv,
      pow_one, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_natCast, Nat.cast_pow]
  have ht := tendsto_integral_haarBall hι hp.ne_zero hl (denominator_of_dvr F hp) hd
  rw [he] at ht
  have hk : Tendsto (fun k : ℕ => k * 2) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by simp only [id]; omega) tendsto_id
  refine (ht.comp hk).congr' (Eventually.of_forall fun k => ?_)
  exact (integral_haarBall hι hp.ne_zero hl hv
    (f := fun Y => f (scaledCell π Y)) (W := cellValue π f (k*2))
    (fun A => (hf.cell_reduce hp (k*2) A).symm)).2

end RamifiedSiegelSeries.Local

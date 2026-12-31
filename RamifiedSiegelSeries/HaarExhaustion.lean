module

public import RamifiedSiegelSeries.HaarIntegral
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Recovering the global integral in the domain of absolute convergence

Every vector over the fraction field of a DVR has a common denominator
that is a power of the uniformizer. This gives a countable increasing
exhaustion. The final statement distinguishes the stable value of the
truncations from the usual Bochner integral, which needs integrability.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Filter
open scoped Topology

variable {O F ι : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}

theorem denominator_of_dvr (F : Type*) [Field F] [Algebra O F] [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O F] (hπ : Irreducible π) (z : F) :
    ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := O) z
  obtain ⟨r, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (x := y) (by simpa using hy) hπ
  have hy' : algebraMap O F y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  refine ⟨r, x * ↑u, ?_⟩
  rw [← map_pow, ← hu, map_mul, map_mul, mul_comm (algebraMap O F y * _), ← mul_assoc,
    div_mul_cancel₀ _ hy']

theorem denominator_mono {z : F} {r s : ℕ} (hrs : r ≤ s)
    (hz : ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z) :
    ∃ a : O, algebraMap O F a = algebraMap O F π ^ s * z := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨π ^ (s-r) * a, ?_⟩
  rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hrs]

theorem fractionalVectors_mono (F : Type*) [Field F] [Algebra O F] (π : O) (ι : Type*) :
    Monotone (fun r : ℕ => fractionalVectors F π r ι) :=
  fun _ _ h _ hx i => denominator_mono h (hx i)

theorem iUnion_fractionalVectors [Fintype ι]
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z) :
    (⋃ r : ℕ, fractionalVectors F π r ι) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
  choose k hk using fun i => hden (x i)
  exact ⟨Finset.univ.sup k, fun i => denominator_mono
    (Finset.le_sup (f := k) (Finset.mem_univ i)) (hk i)⟩

variable [MeasurableSpace F] [MeasurableAdd F] [∀ r, Fintype (Level π r)]
    {μ : Measure (Sym2 (Fin n) → F)} {f : (Sym2 (Fin n) → F) → ℂ}

theorem tendsto_integral_haarBall (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n))
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    (hf : Integrable f μ) :
    Tendsto (fun r : ℕ => ∫ x in haarBall F π r n, f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h := tendsto_setIntegral_of_monotone
    (fun r => fractionalVectors_measurable (r := r) hι hπ hl)
    (fractionalVectors_mono F π (Sym2 (Fin n))) hf.integrableOn
  rw [iUnion_fractionalVectors hden, setIntegral_univ] at h
  exact h

theorem integral_eq_of_eventually (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n))
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    {v : ℂ} (hf : Integrable f μ) (hv : ∀ᶠ r : ℕ in atTop, (∫ x in haarBall F π r n, f x ∂μ) = v) :
    (∫ x, f x ∂μ) = v :=
  tendsto_nhds_unique_of_eventuallyEq
    (tendsto_integral_haarBall hι hπ hl hden hf) tendsto_const_nhds hv

end RamifiedSiegelSeries.Local

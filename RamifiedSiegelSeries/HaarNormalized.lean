module

public import RamifiedSiegelSeries.HaarIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Normalized additive Haar measure on symmetric matrices

The independent entries identify the integral symmetric matrices with a
finite product of copies of the integers. This compact open lattice is
the normalization set in Mathlib's construction of additive Haar measure.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory TopologicalSpace

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [TopologicalSpace F]

omit [TopologicalSpace F] in
theorem haarLattice_eq_pi (O F : Type*) [CommRing O] [Field F] [Algebra O F] (n : ℕ) :
    haarLattice O F n = Set.univ.pi (fun _ => Set.range (algebraMap O F)) := by
  ext x
  simp [haarLattice, integralVectors, Set.mem_pi, Set.mem_range]

theorem haarLattice_open (n : ℕ) (ho : IsOpen (Set.range (algebraMap O F))) :
    IsOpen (haarLattice O F n) := by
  rw [haarLattice_eq_pi]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => ho)

theorem haarLattice_compact (n : ℕ) (hc : IsCompact (Set.range (algebraMap O F))) :
    IsCompact (haarLattice O F n) := by
  rw [haarLattice_eq_pi]
  exact isCompact_univ_pi (fun _ => hc)

def positiveLattice (n : ℕ) (ho : IsOpen (Set.range (algebraMap O F)))
    (hc : IsCompact (Set.range (algebraMap O F))) : PositiveCompacts (Sym2 (Fin n) → F) :=
  ⟨⟨haarLattice O F n, haarLattice_compact n hc⟩, by
    change (interior (haarLattice O F n)).Nonempty
    rw [(haarLattice_open n ho).interior_eq]
    exact ⟨0,fun _ => ⟨0,map_zero _⟩⟩⟩

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem haarLattice_measurable (n : ℕ) (ho : IsOpen (Set.range (algebraMap O F))) :
    MeasurableSet (haarLattice O F n) := (haarLattice_open n ho).measurableSet

variable [IsTopologicalAddGroup F]

def normalizedHaar (n : ℕ) (ho : IsOpen (Set.range (algebraMap O F)))
    (hc : IsCompact (Set.range (algebraMap O F))) : Measure (Sym2 (Fin n) → F) :=
  Measure.addHaarMeasure (positiveLattice n ho hc)

theorem normalizedHaar_volume (n : ℕ) (ho : IsOpen (Set.range (algebraMap O F)))
    (hc : IsCompact (Set.range (algebraMap O F))) :
    normalizedHaar n ho hc (haarLattice O F n) = 1 :=
  Measure.addHaarMeasure_self (K₀ := positiveLattice n ho hc)

instance normalizedHaar_invariant (n : ℕ) (ho : IsOpen (Set.range (algebraMap O F)))
    (hc : IsCompact (Set.range (algebraMap O F))) : (normalizedHaar n ho hc).IsAddLeftInvariant := by
  unfold normalizedHaar
  infer_instance

instance normalizedHaar_isHaar [LocallyCompactSpace F] (n : ℕ)
    (ho : IsOpen (Set.range (algebraMap O F))) (hc : IsCompact (Set.range (algebraMap O F))) :
    (normalizedHaar n ho hc).IsAddHaarMeasure := by
  unfold normalizedHaar
  infer_instance

theorem normalizedHaar_unique {n : ℕ} (ho : IsOpen (Set.range (algebraMap O F)))
    (hc : IsCompact (Set.range (algebraMap O F))) (μ : Measure (Sym2 (Fin n) → F))
    [SigmaFinite μ] [μ.IsAddLeftInvariant] (hv : μ (haarLattice O F n) = 1) :
    normalizedHaar n ho hc = μ :=
  (Measure.addHaarMeasure_eq_iff (positiveLattice n ho hc) μ).mpr hv

end RamifiedSiegelSeries.Local

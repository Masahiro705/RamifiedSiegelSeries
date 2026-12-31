module

public import RamifiedSiegelSeries.HaarMeasure
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# An atomless auxiliary measure from the normalized lattice

Project the restriction of Haar measure to a single coordinate.
All integral translates of a singleton have the same mass.
Translation by distinct powers of the uniformizer shows this mass is zero.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory
open scoped ENNReal

variable {n : ℕ} {ι O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableSingletonClass F]

omit [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableSingletonClass F] in
theorem lattice_scalar_translate (a : O) (x : ι → F) :
    ((fun _ => algebraMap O F a) + x) ∈ integralVectors O F ι ↔ x ∈ integralVectors O F ι := by
  constructor
  · intro h i
    obtain ⟨b,hb⟩ := h i
    exact ⟨b - a, by rw [map_sub, hb, Pi.add_apply, add_sub_cancel_left]⟩
  · intro h i
    obtain ⟨b,hb⟩ := h i
    exact ⟨a + b, by rw [map_add, hb]; rfl⟩

theorem projection_singleton_translate {μ : Measure (ι → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (integralVectors O F ι)) (i : ι) (a : O) (t : F) :
    (μ.restrict (integralVectors O F ι)).map (fun x => x i) {algebraMap O F a + t} =
      (μ.restrict (integralVectors O F ι)).map (fun x => x i) {t} := by
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    Measure.restrict_apply' hl, Measure.restrict_apply' hl,
    ← measure_preimage_add μ (fun _ => algebraMap O F a)]
  congr 1
  ext x
  change (algebraMap O F a + x i = algebraMap O F a + t ∧
    (fun _ => algebraMap O F a) + x ∈ integralVectors O F ι) ↔ _
  rw [add_right_inj, lattice_scalar_translate]
  rfl

variable [IsDomain O] [IsFractionRing O F] {π : O}

theorem projection_null_singleton {μ : Measure (ι → F)} [μ.IsAddLeftInvariant]
    (hp : Irreducible π) (hl : MeasurableSet (integralVectors O F ι))
    (hv : μ (integralVectors O F ι) = 1) (i : ι) :
    NullSingletonClass ((μ.restrict (integralVectors O F ι)).map (fun x => x i)) := by
  let ν := (μ.restrict (integralVectors O F ι)).map (fun x => x i)
  have hfinite : IsFiniteMeasure (μ.restrict (integralVectors O F ι)) :=
    isFiniteMeasure_restrict.mpr (by rw [hv]; exact ENNReal.one_ne_top)
  constructor
  intro t
  let s (k : ℕ) := ({algebraMap O F (π^k) + t} : Set F)
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro k l hne
    apply Set.disjoint_singleton.mpr
    intro he
    apply hne
    exact pow_injective_of_not_isUnit hp.not_isUnit hp.ne_zero
      (IsFractionRing.injective O F (add_right_cancel he))
  have hmass (k : ℕ) : ν (s k) = ν {t} := projection_singleton_translate hl i _ t
  by_contra he
  apply measure_ne_top ν (⋃ k, s k)
  rw [measure_iUnion hd (fun _ => measurableSet_singleton _)]
  simp only [hmass]
  exact ENNReal.tsum_const_eq_top_of_ne_zero he

/-- In positive degree the normalized measure on the symmetric matrices
already supplies an atomless auxiliary measure on the field. -/
theorem exists_scalar_measure {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hp : Irreducible π) (hn : 0 < n) (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) :
    ∃ ν : Measure F, SFinite ν ∧ NullSingletonClass ν ∧ NeZero ν := by
  let j : Fin n := ⟨0,hn⟩
  let i : Sym2 (Fin n) := s(j,j)
  let ν := (μ.restrict (haarLattice O F n)).map (fun x => x i)
  have hv' : ν Set.univ = 1 := by
    rw [show ν = _ from rfl, Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply' hl, Set.univ_inter, hv]
  have : IsProbabilityMeasure ν := ⟨hv'⟩
  exact ⟨ν, inferInstance, projection_null_singleton hp hl hv i, inferInstance⟩

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.HaarDilation
public import RamifiedSiegelSeries.HaarShell

/-!
# Volumes in rank one

The inverse of a dilation by an element of exact denominator π^r
takes the unit lattice to π^r O. Its measure is the reciprocal of the
number of cosets in the corresponding fractional lattice.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Local
open MeasureTheory
open scoped ENNReal

variable {O F : Type*} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [MeasurableSpace F] [MeasurableAdd₂ F] {π : O} {r : ℕ}
    {μ : Measure (Sym2 (Fin 1) → F)} [μ.IsAddLeftInvariant]

/-- Mass of the large ball in the single entry coordinate. -/
theorem haarBall_volume_one [Finite (Level π 1)]
    (hι : Function.Injective (algebraMap O F)) (hp : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1) (r : ℕ) :
    μ (haarBall F π r 1) = (Nat.card (Level π 1) : ℝ≥0∞) ^ r := by
  classical
  let := @Fintype.ofFinite (Level π r) (level_finite hp r)
  rw [haarBall_volume hι hp hl hv, show 1 * (1+1) / 2 = (1 : ℕ) by rfl, pow_one, Nat.cast_pow]

variable [MeasurableMul F] [SigmaFinite μ]

/-- The Jacobian is determined by the exact denominator of `a`. -/
theorem dilate_volume_one [Finite (Level π 1)]
    (hι : Function.Injective (algebraMap O F)) (hp : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    {a : F} (ha : a ≠ 0) {u : Oˣ} (hu : algebraMap O F π ^ r * a = algebraMap O F u) :
    μ (dilate _ ha ⁻¹' haarLattice O F 1) = ((Nat.card (Level π 1) : ℝ≥0∞)^r)⁻¹ := by
  have hm : MeasurableSet (haarBall F π r 1) := by
    let := @Fintype.ofFinite (Level π r) (level_finite hp r)
    exact fractionalVectors_measurable hι hp hl
  have he : dilate _ ha ⁻¹' haarBall F π r 1 = haarLattice O F 1 := by
    ext y
    refine forall_congr' fun i => ?_
    change algebraMap O F π ^ r * (a * y i) ∈ Set.range (algebraMap O F) ↔
      y i ∈ Set.range (algebraMap O F)
    rw [← mul_assoc, hu, mem_integral_unit]
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have h := congrArg (fun ν => ν (haarBall F π r 1)) (map_dilate hl hv ha)
  change μ.map (dilate _ ha) (haarBall F π r 1) =
    (μ (dilate _ ha ⁻¹' haarLattice O F 1) • μ) (haarBall F π r 1) at h
  rw [Measure.map_apply (dilate _ ha).measurable hm, he, hv, smul_apply, smul_eq_mul,
    haarBall_volume_one hι hp hl hv] at h
  exact h.symm

/-- Rank one integral coordinate. -/
def coordOne (y : Sym2 (Fin 1) → F) := y s(0,0)

omit [IsDomain O] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F] in
theorem mem_haarLattice_one (y : Sym2 (Fin 1) → F) :
    y ∈ haarLattice O F 1 ↔ coordOne y ∈ Set.range (algebraMap O F) := by
  refine ⟨fun h => h s(0,0), fun h i => ?_⟩
  rw [Subsingleton.elim i s(0,0)]
  exact h

def piLattice (F : Type*) [Field F] [Algebra O F] (π : O) : Set (Sym2 (Fin 1) → F) :=
  {y | coordOne y ∈ Set.range (fun a : O => algebraMap O F (π * a))}

omit [IsDomain O] [MeasurableAdd₂ F] in
theorem piLattice_eq (hp : algebraMap O F π ≠ 0) :
    piLattice F π = dilate _ (inv_ne_zero hp) ⁻¹' haarLattice O F 1 := by
  ext y
  rw [Set.mem_preimage, mem_haarLattice_one]
  change coordOne y ∈ Set.range (fun a : O => algebraMap O F (π * a)) ↔
    (algebraMap O F π)⁻¹ * coordOne y ∈ Set.range (algebraMap O F)
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b, ?_⟩
    simp only [← hb, map_mul, inv_mul_cancel_left₀ hp]
  · rintro ⟨b,hb⟩
    refine ⟨b, ?_⟩
    simp only [map_mul, hb, mul_inv_cancel_left₀ hp]

theorem piLattice_volume [Finite (Level π 1)]
    (hι : Function.Injective (algebraMap O F)) (hp : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1) :
    μ (piLattice F π) = (Nat.card (Level π 1) : ℝ≥0∞)⁻¹ := by
  have hp' : algebraMap O F π ≠ 0 := fun h => hp (hι (h.trans (map_zero _).symm))
  rw [piLattice_eq hp', dilate_volume_one (r := 1) (u := 1) hι hp hl hv (inv_ne_zero hp')
    (by rw [pow_one, mul_inv_cancel₀ hp', Units.val_one, map_one]), pow_one]

end RamifiedSiegelSeries.Local

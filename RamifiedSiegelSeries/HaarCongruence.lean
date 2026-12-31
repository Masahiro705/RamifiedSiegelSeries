module

public import RamifiedSiegelSeries.HaarShell
public import RamifiedSiegelSeries.Fiber
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Unimodular integral congruences preserve the normalized measure

The pushforward is translation-invariant, and has the same value on the
integral lattice. Uniqueness for σ-finite measures on a measurable group
therefore gives equality, without computing a Jacobian.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ}

/-- Change of variables on the independent entries of a symmetric matrix. -/
def congruenceCoords (g : Matrix (Fin n) (Fin n) F) (x : Sym2 (Fin n) → F) :
    Sym2 (Fin n) → F :=
  symEntryEquiv n F (congruence g ((symEntryEquiv n F).symm x))

theorem congruenceCoords_apply (g : Matrix (Fin n) (Fin n) F) (x : Sym2 (Fin n) → F)
    (i j : Fin n) :
    congruenceCoords g x s(i,j) = (g * ((symEntryEquiv n F).symm x).val * gᵀ) i j := rfl

theorem congruenceCoords_add (g : Matrix (Fin n) (Fin n) F) (x y : Sym2 (Fin n) → F) :
    congruenceCoords g (x+y) = congruenceCoords g x + congruenceCoords g y := by
  funext p
  induction p using Sym2.inductionOn with
  | mk i j =>
    rw [Pi.add_apply, congruenceCoords_apply, congruenceCoords_apply, congruenceCoords_apply]
    have he : ((symEntryEquiv n F).symm (x+y)).val =
        ((symEntryEquiv n F).symm x).val + ((symEntryEquiv n F).symm y).val := rfl
    rw [he, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

theorem congruenceCoords_inverse {g h : Matrix (Fin n) (Fin n) F} (he : h * g = 1) :
    Function.LeftInverse (congruenceCoords h) (congruenceCoords g) := by
  intro x
  unfold congruenceCoords
  rw [Equiv.symm_apply_apply]
  refine (congrArg (symEntryEquiv n F) ?_).trans ((symEntryEquiv n F).apply_symm_apply x)
  apply Subtype.ext
  change h * (g * _ * gᵀ) * hᵀ = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.mul_assoc,
    ← transpose_mul, he, transpose_one, Matrix.mul_one]

theorem congruenceCoords_lattice (g : Matrix (Fin n) (Fin n) O)
    {x : Sym2 (Fin n) → F} (hx : x ∈ haarLattice O F n) :
    congruenceCoords (g.map (algebraMap O F)) x ∈ haarLattice O F n := by
  choose a ha using (show ∀ i, ∃ a : O, algebraMap O F a = x i from hx)
  let A := ((symEntryEquiv n O).symm a).val
  have hA : A.map (algebraMap O F) = ((symEntryEquiv n F).symm x).val :=
    Matrix.ext fun i j => ha s(i,j)
  intro p
  induction p using Sym2.inductionOn with
  | mk i j =>
    refine ⟨(g * A * gᵀ) i j, ?_⟩
    change ((g * A * gᵀ).map (algebraMap O F)) i j = _
    rw [Matrix.map_mul, Matrix.map_mul, hA, transpose_map]
    rfl


theorem sigmaFinite_of_lattice [IsDomain O] [MeasurableSpace F] [MeasurableAdd F]
    {π : O} [∀ r, Fintype (Level π r)] {μ : Measure (Sym2 (Fin n) → F)}
    [μ.IsAddLeftInvariant] (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z) :
    SigmaFinite μ := by
  refine Measure.sigmaFinite_of_countable
    (Set.countable_range fun r => haarBall F π r n) ?_ ?_
  · rintro _ ⟨r, rfl⟩
    rw [haarBall_volume hι hπ hl hv]
    exact ENNReal.natCast_lt_top _
  · rw [Set.sUnion_range]
    exact iUnion_fractionalVectors hden

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]

theorem measurable_congruenceCoords (g : Matrix (Fin n) (Fin n) F) :
    Measurable (congruenceCoords g) := by
  apply Measurable.of_eval
  intro p
  induction p using Sym2.inductionOn with
  | mk i j =>
    simp only [congruenceCoords_apply, Matrix.mul_apply]
    apply Finset.measurable_fun_sum
    intro k _
    apply Measurable.mul_const
    apply Finset.measurable_fun_sum
    intro l _
    exact (measurable_pi_apply s(l,k)).const_mul _

def congruenceMeasurableEquiv {g : Matrix (Fin n) (Fin n) F} (hg : IsUnit g) :
    (Sym2 (Fin n) → F) ≃ᵐ (Sym2 (Fin n) → F) where
  toFun := congruenceCoords g
  invFun := congruenceCoords g⁻¹
  left_inv := congruenceCoords_inverse (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg))
  right_inv := congruenceCoords_inverse (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg))
  measurable_toFun := measurable_congruenceCoords _
  measurable_invFun := measurable_congruenceCoords _

theorem measurePreserving_congruence [MeasurableNeg F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    {g : Matrix (Fin n) (Fin n) O} (hg : IsUnit g) :
    MeasurePreserving (congruenceCoords (g.map (algebraMap O F))) μ μ := by
  let G := g.map (algebraMap O F)
  have hg' : IsUnit G := hg.map (algebraMap O F).mapMatrix
  let e := congruenceMeasurableEquiv hg'
  have hpre : congruenceCoords G ⁻¹' haarLattice O F n = haarLattice O F n := by
    ext x
    exact ⟨fun hx => by
      have hi : (g⁻¹).map (algebraMap O F) * G = 1 := by
        change (algebraMap O F).mapMatrix g⁻¹ * (algebraMap O F).mapMatrix g = 1
        rw [← map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg), map_one]
      have := congruenceCoords_lattice g⁻¹ (x := congruenceCoords G x) (O := O) hx
      rwa [congruenceCoords_inverse hi x] at this, congruenceCoords_lattice g⟩
  have hmap : μ.map (congruenceCoords G) (haarLattice O F n) = 1 := by
    rw [Measure.map_apply (measurable_congruenceCoords _) hl, hpre, hv]
  let L : (Sym2 (Fin n) → F) →ₙ+ (Sym2 (Fin n) → F) :=
    ⟨congruenceCoords G, congruenceCoords_add G⟩
  have : SigmaFinite (μ.map (congruenceCoords G)) := e.sigmaFinite_map
  have : (μ.map (congruenceCoords G)).IsAddLeftInvariant :=
    isAddLeftInvariant_map (μ := μ) L (measurable_congruenceCoords G) e.surjective
  refine ⟨measurable_congruenceCoords _, ?_⟩
  ext1 t _
  have hu := measure_add_measure_eq (μ.map (congruenceCoords G)) μ (haarLattice O F n) t
    (by rw [hv]; exact one_ne_zero) (by rw [hv]; exact ENNReal.one_ne_top)
  rw [hmap, hv, one_mul, one_mul] at hu
  exact hu.symm

end RamifiedSiegelSeries.Local

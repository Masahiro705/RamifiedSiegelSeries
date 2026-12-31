module

public import RamifiedSiegelSeries.HaarCongruence
public import RamifiedSiegelSeries.StandardOperator

/-!
# Congruence invariance on the output of the standard intertwiner

A left Levi translation at the target is moved into the integration
variable by an integral congruence. There is no change of volume, and
the inducing character is trivial on the chosen principal subgroup.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix

variable {n c : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

theorem intertwiningKernel_levi (hf : IsSiegelSection π c χ f)
    (g : Matrix (Fin n) (Fin n) O) (hg : IsUnit g)
    (hd : ∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j)
    (B : Block n F) (y : Sym2 (Fin n) → F) :
    intertwiningKernel f (levi (g.map (algebraMap O F)) * B) y =
    intertwiningKernel f B (congruenceCoords ((gᵀ).map (algebraMap O F)) y) := by
  have hF : IsUnit ((gᵀ).map (algebraMap O F)) :=
    ((isUnit_transpose g).mpr hg).map (algebraMap O F).mapMatrix
  have hχ : χ ((gᵀ).map (algebraMap O F)).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose]
    exact hf.trivial _ (det_principal hd)
  unfold intertwiningKernel congruenceCoords
  rw [Equiv.symm_apply_apply, ← bigCell_levi _ hF, ← transpose_map, transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc, hf.levi_mul _ hF, hχ, one_mul]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableNeg F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]

theorem intertwiner_levi (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hf : IsSiegelSection π c χ f)
    (g : Matrix (Fin n) (Fin n) O) (hg : IsUnit g)
    (hd : ∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j)
    (B : Block n F) :
    intertwiner μ f (levi (g.map (algebraMap O F)) * B) = intertwiner μ f B := by
  have hgt := (isUnit_transpose g).mpr hg
  have hF : IsUnit ((gᵀ).map (algebraMap O F)) := hgt.map (algebraMap O F).mapMatrix
  unfold intertwiner
  simp_rw [intertwiningKernel_levi hf g hg hd B]
  exact (measurePreserving_congruence hl hv hgt).integral_comp
    (congruenceMeasurableEquiv hF).measurableEmbedding (intertwiningKernel f B)

theorem intertwiner_congruence (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hf : IsSiegelSection π c χ f)
    (g : Matrix (Fin n) (Fin n) O) (hg : IsUnit g)
    (hd : ∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j) (X : Sym n F) :
    intertwiner μ f (bigCell (congruence (g.map (algebraMap O F)) X)) =
      intertwiner μ f (bigCell X) := by
  have hF : IsUnit (g.map (algebraMap O F)) := hg.map (algebraMap O F).mapMatrix
  have ht (i j : Fin n) : π^c ∣ gᵀ i j - (1 : Matrix (Fin n) (Fin n) O) i j := by
    have e : (1 : Matrix (Fin n) (Fin n) O) i j = (1 : Matrix (Fin n) (Fin n) O) j i :=
      congrArg (fun M => M j i) (transpose_one (n := Fin n) (α := O))
    rw [e]
    exact hd j i
  rw [← bigCell_levi _ hF, ← transpose_map]
  refine Eq.trans ?_ (intertwiner_levi hl hv hf g hg hd (bigCell X))
  simp only [intertwiner, intertwiningKernel, ← Matrix.mul_assoc,
    hf.mul_levi _ _ ((isUnit_transpose g).mpr hg) ht]

end RamifiedSiegelSeries.Local

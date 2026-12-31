module

public import RamifiedSiegelSeries.HaarMeasure
public import RamifiedSiegelSeries.SectionLift

/-!
# From the normalized Haar integral to the finite Siegel sum

All matrix entries are parametrized by unordered pairs, so there are
n(n+1)/2 independent integration coordinates. The coefficient matrix
before symmetrization is used even when two is not a unit.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory

variable {n r : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}

theorem mem_residueCell_lift (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    {s : Sym2 (Fin n) → Level π r} {x : Sym2 (Fin n) → F} (hx : x ∈ residueCell F π r s) :
    ∃ A : Sym n O, (symEntryEquiv n F).symm x = fractionSym F π r A ∧
      (symEntryEquiv n (Level π r)).symm s = reduceSym π r A := by
  choose a ha hs using (show ∀ i, ∃ a : O, algebraMap O F a =
    algebraMap O F π ^ r * x i ∧ residue π r a = s i from hx)
  have hp : algebraMap O F π ^ r ≠ 0 :=
    pow_ne_zero r (fun h => hπ (hι (h.trans (map_zero _).symm)))
  refine ⟨(symEntryEquiv n O).symm a, Subtype.ext (Matrix.ext fun i j => ?_),
    Subtype.ext (Matrix.ext fun i j => ?_)⟩
  · change x s(i,j) = (algebraMap O F π ^ r)⁻¹ * algebraMap O F (a s(i,j))
    rw [ha, inv_mul_cancel_left₀ hp]
  · exact (hs s(i,j)).symm

theorem pair_fractionSym (C : Matrix (Fin n) (Fin n) O) (A : Sym n O) (π : O) (r : ℕ) :
    pair (C.map (algebraMap O F)) (fractionSym F π r A).val =
      (algebraMap O F π ^ r)⁻¹ * algebraMap O F (pair C A.val) := by
  simp only [pair, fractionSym_apply, Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_reduceSym (C : Matrix (Fin n) (Fin n) O) (A : Sym n O) (π : O) (r : ℕ) :
    pair (reduceMatrix π r C) (reduceSym π r A).val = residue π r (pair C A.val) := by
  simp only [pair, reduceMatrix_apply, reduceSym_apply, map_sum, map_mul]

/-- The oscillatory integrand, in the coordinates of independent entries. -/
def siegelIntegrand (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O)
    (f : Sym n F → ℂ) (x : Sym2 (Fin n) → F) : ℂ :=
  let X := (symEntryEquiv n F).symm x
  f X * ψ (-pair (C.map (algebraMap O F)) X.val)

variable [MeasurableSpace F]

/-- The truncated Haar integral, with π⁻ʳ as the denominator bound. -/
def siegelIntegral (π : O) (r : ℕ) (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (f : Sym n F → ℂ) : ℂ :=
  ∫ x in haarBall F π r n, siegelIntegrand ψ C f x ∂μ

variable [MeasurableAdd F] [Fintype (Level π r)] [DecidableEq (Level π r)]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem integral_haarBall (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    {f : Sym n F → ℂ} {W : Sym n (Level π r) → ℂ}
    (hf : ∀ A, f (fractionSym F π r A) = W (reduceSym π r A)) :
    IntegrableOn (fun x => f ((symEntryEquiv n F).symm x)) (haarBall F π r n) μ ∧
    (∫ x in haarBall F π r n, f ((symEntryEquiv n F).symm x) ∂μ) = ∑ S, W S := by
  rw [← (symEntryEquiv n (Level π r)).symm.sum_comp W]
  apply integral_fractionalVectors hι hπ hl hv
  intro s x hx
  obtain ⟨A, hx, hs⟩ := mem_residueCell_lift hι hπ hx
  exact (congrArg f hx).trans ((hf A).trans (congrArg W hs.symm))

theorem siegelIntegral_eq_weightedSum (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    {ψ : AddChar F ℂ} {ψr : AddChar (Level π r) ℂ} (C : Matrix (Fin n) (Fin n) O)
    {f : Sym n F → ℂ} {W : Sym n (Level π r) → ℂ}
    (hψ : ∀ a, ψ ((algebraMap O F π ^ r)⁻¹ * algebraMap O F a) = ψr (residue π r a))
    (hf : ∀ A, f (fractionSym F π r A) = W (reduceSym π r A)) :
    siegelIntegral π r μ ψ C f = weightedSum ψr (reduceMatrix π r C) W := by
  refine (integral_haarBall (r := r) hι hπ hl hv
    (f := fun X => f X * ψ (-pair (C.map (algebraMap O F)) X.val))
    (W := fun S => W S * ψr (-pair (reduceMatrix π r C) S.val)) ?_).2
  intro A
  rw [hf, pair_fractionSym, pair_reduceSym, ← mul_neg, ← map_neg, hψ, map_neg]

end RamifiedSiegelSeries.Local

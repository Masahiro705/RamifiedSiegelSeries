module

public import RamifiedSiegelSeries.LongGamma
public import RamifiedSiegelSeries.OpenCell
public import RamifiedSiegelSeries.HaarDual
public import RamifiedSiegelSeries.RankOneMatrix

/-!
# The vector functional equation in the Weyl basis

Here the matrix is defined directly by the standard intertwining
integral, not by an eigenvector expansion. The equality is proved for
each column using the scalar functional equation and open-cell reduction.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory

variable {n h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {χ χ' : F → ℂ} {ψ : AddChar F ℂ} {m : F → ℝ} {f : Block n F → ℂ}
    {C : Matrix (Fin n) (Fin n) O}

def integralMatrix (O : Type*) [CommRing O] [Algebra O F] [MeasurableSpace F]
    (μ : Measure (Sym2 (Fin n) → F)) (b : Fin (n+1) → Block n F → ℂ) : Square n :=
  Matrix.of fun i j => weylValue O (intertwiner μ (b j)) i

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}
    [μ.IsAddLeftInvariant]

theorem stableSeries_expansion [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ) (hb : PolarBound π h C)
    (hχ : TameQuadratic π χ) (hf : RamifiedSection π 1 χ f)
    {b : Fin (n+1) → Block n F → ℂ} (hs : ∀ t, StandardSection π χ t (b t)) :
    stableSeries π μ ψ C f = ∑ i, weylValue O f i * stableSeries π μ ψ C (b i) := by
  classical
  let d := cutoff h 1 h
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero d)
  have he : (2:O) ∣ π^h ∨ h ≤ h := Or.inr le_rfl
  have H (g : Block n F → ℂ) (hg : RamifiedSection π 1 χ g) :
      stableSeries π μ ψ C g = periodSum hψ C g d := by
    rw [← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1)
      hg.toSiegel.cellLaws hb he d le_rfl]
    exact truncatedSeries_eq hl hv hψ C hg.toSiegel.mul_unipotent
  rw [H f hf]
  simp_rw [fun i => H (b i) (hs i).1]
  unfold periodSum weightedSum sectionWeight
  simp_rw [openCell_expansion hp ht hχ hf hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum, mul_assoc]

variable [MeasurableAdd₂ F] [MeasurableNeg F] [MeasurableMul₂ F] [MeasurableSingletonClass F]

/-- The coefficient matrix relates the input and the reflected twists.
Both families are normalized at the same Weyl representatives. -/
theorem matrix_functional_equation
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ) (hb : PolarBound π h C)
    (hm : InverseNorm π m) (hχ : TameQuadratic π χ) (hχ' : TameQuadratic π χ')
    (hdual : ∀ x : F, x ≠ 0 → χ' x = χ x⁻¹ * (m x : ℂ)^(n+1))
    (hu : ∀ a : O, IsUnit a → χ' (algebraMap O F a) = χ (algebraMap O F a))
    (hr : AbsoluteRegion π n χ)
    {b b' : Fin (n+1) → Block n F → ℂ} (hs : ∀ t, StandardSection π χ t (b t))
    (hs' : ∀ t, StandardSection π χ' t (b' t)) (j : Fin (n+1)) :
    ∑ i, integralMatrix O μ b i j * stableSeries π μ ψ C (b' i) =
      gammaIntegral π (h+1) μ ψ C χ * stableSeries π μ ψ C (b j) := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
  have hd : cutoff h 1 0 ≤ h+1 := by simp [cutoff]
  have hsec := (hs j).1.intertwiner_section hp (by decide) hl hv hm hdual hu
  exact (stableSeries_expansion hl hv hp ht hψ hb hχ' hsec hs').symm.trans
    (stable_functional_equation ν hl hv hp hψ (by decide) (hs j).1 hb he hd
      ((hs j).converges hl hv hp hχ.unitParameter hr _))

end RamifiedSiegelSeries.Local

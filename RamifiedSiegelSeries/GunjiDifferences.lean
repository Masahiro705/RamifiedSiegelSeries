module

public import RamifiedSiegelSeries.GunjiCharacteristic
public import RamifiedSiegelSeries.GunjiStep

/-! # Differences in the characteristic basis of the quadratic U(p) -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix MeasureTheory Filter Gunji
open scoped Topology

theorem Gunji.tri_difference {m : ℕ} {x y : CVec (m+1)} {u : CVec m} {c : ℂ}
    (A : ℕ → ℕ → ℂ) (h : ∀ i : Fin (m+1), x i.castSucc - y i.castSucc = c * u i)
    (ht : x (Fin.last (m+1)) = y (Fin.last (m+1))) (j : Fin (m+1)) :
    (tri (m+1) A *ᵥ x) j.castSucc - (tri (m+1) A *ᵥ y) j.castSucc =
      c * (tri m A *ᵥ u) j := by
  simp only [mulVec,dotProduct,← Finset.sum_sub_distrib,← mul_sub]
  rw [Fin.sum_univ_castSucc,ht,sub_self,mul_zero,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h,mul_left_comm]; rfl

namespace Local
variable {m e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} [μ.IsAddLeftInvariant]
    {ν : Measure (Sym2 (Fin m) → F)} [ν.IsAddLeftInvariant]
    {ω : F → ℂ} {β z : ℂ} {ψ : AddChar F ℂ}
    {A : Fin m → ℕ} {α : Fin m → O} {a : O}
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)

include hl hv hl' hv' hp ht hψ hω hz hα ha hA

omit hA in
/-- One step, including the move from one below a maximum to a tie. -/
theorem characteristic_one_step (h : ∀ i, A i ≤ e+1) (σ : ℂ) (i : Fin (m+1)) :
    characteristicSeries π μ ψ (raiseForm π A α a (e+1)) ω σ i.castSucc -
      characteristicSeries π μ ψ (raiseForm π A α a e) ω σ i.castSucc =
    oneStepCoeff (seriesParams hψ ω z σ) A (signs ω α)
        (ω (algebraMap O F (-a))) e *
      characteristicSeries π ν ψ (diagonal (diagonalData π A α)) ω σ i := by
  apply tri_difference _ (siegel_one_step hp ht hψ hω hz hα ha hl hv hl' hv' h σ)
  simp only [uncenteredSeries,siegelSeries_last hl hv hp hψ hω]

/-- Two-step difference with the coefficient given by three adjacent layers. -/
theorem characteristic_two_step (hπ : ω (algebraMap O F π)^2 = 1) (σ : ℂ) (i : Fin (m+1)) :
    characteristicSeries π μ ψ (raiseForm π A α a (e+2)) ω σ i.castSucc -
      characteristicSeries π μ ψ (raiseForm π A α a e) ω σ i.castSucc =
    gunjiStep hψ ω z A α a e σ *
      characteristicSeries π ν ψ (diagonal (diagonalData π A α)) ω σ i := by
  apply tri_difference _ (siegel_two_step hp ht hψ hω hz hα ha hl hv hl' hv' hπ hA σ)
  simp only [uncenteredSeries,siegelSeries_last hl hv hp hψ hω]

theorem completed_two_step (hπ : ω (algebraMap O F π)^2 = 1) (β σ : ℂ) (i : Fin (m+1)) :
    completedSeries π μ ψ (raiseForm π A α a (e+2)) ω β σ i.castSucc -
      completedSeries π μ ψ (raiseForm π A α a e) ω β σ i.castSucc =
    gunjiStep hψ ω z A α a e σ *
      completedSeries π ν ψ (diagonal (diagonalData π A α)) ω β σ i := by
  simp only [completedSeries_apply, Fin.val_castSucc,← mul_sub,
    characteristic_two_step hl hv hl' hv' hp ht hψ hω hz hα ha hA hπ]
  ring

end Local
end RamifiedSiegelSeries

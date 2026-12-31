module

public import RamifiedSiegelSeries.AtInfinityComparison
public import RamifiedSiegelSeries.RankOrbits

/-! # From the local integral to the compressed Fourier matrix

Only the field cardinality has to be matched. The rectangular comparison
therefore works for any realization of the finite residue field.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open AtInfinity Local Matrix Filter MeasureTheory
open scoped Topology

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype K] {B : V →ₗ[K] V →ₗ[K] K} {m n : ℕ}
    {O F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} [Finite (Level π 1)] [Field F] [Algebra O F] [IsFractionRing O F]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ}

/-- Theorem 14.2 as a single limit statement on the original integral.
No condition comparing the Witt index with the number of columns is required. -/
theorem local_limit (h : SplitOdd B m) (hc : Fintype.card K = Nat.card (Level π 1))
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))
    (i : Fin (min m n + 1)) (j : Fin (n+1)) :
    let q := (Fintype.card K : ℝ)
    let ζ := (Real.sqrt q : ℂ) * β
    Tendsto (fun s => (ζ⁻¹ ^ n • (W q m n * delta ζ n *
      (intertwiningMatrix π μ ω s)ᵀ * delta ζ⁻¹ n)) i j)
      (comap Complex.re atTop) (𝓝 ((C q m n * W q m n) i j)) := by
  have hβ0 : β ≠ 0 := by
    have hh := hsq (-1) (by simp)
    have hn : ω (-1) ≠ 0 := fun e => by simp [e] at hh
    have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact fun e => div_ne_zero hn hq (by rw [← hβ,e];norm_num)
  have he := C_mul_W_from_M h hβ0 n
  dsimp only at he ⊢
  rw [he,hc]
  simp only [Matrix.smul_apply,smul_eq_mul,delta,Matrix.mul_diagonal]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  apply Tendsto.const_mul
  apply Tendsto.mul_const
  apply tendsto_finsetSum
  intro k _
  exact (intertwiningMatrix_limit hl hv hp ht hω hsq hβ j k).const_mul _

end RamifiedSiegelSeries.FiniteFourier

module

public import RamifiedSiegelSeries.JacquetPolynomial
public import RamifiedSiegelSeries.PartitionComparison
public import RamifiedSiegelSeries.InsertionDegree

/-!
# Coefficientwise comparison in the local variable

The polynomial defined by the stable integral and the polynomial of the
partition expansion are equal in `ℂ[X]`. Thus at each rank and each power
of `T=q^(-σ)` only configurations of the prescribed total depth contribute,
including when the sum of their weights cancels.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix Finset Polynomial MeasureTheory
open scoped Classical

variable {n : ℕ}

namespace Insertion

theorem poly_coeff_level (p : Params) (A : Fin n → ℕ) (u : Fin n → ℂ) (t k : ℕ) :
    (poly p u A t).coeff k =
      ∑ c ∈ domain A t with level c t = k, weight {p with T := 1} A u c t := by
  rw [poly,finsetSum_coeff,sum_filter]
  apply sum_congr rfl
  intro c _
  rw [coeff_C_mul_X_pow]
  split_ifs <;> grind

end Insertion

namespace Local
open Insertion

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] {z : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))

include hz

theorem jacquetPolynomial_partition (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e))
    (t : Fin (n+1)) :
    jacquetPolynomial hl hv hp ht hψ hω A α hα t =
      poly (seriesParams hψ ω z 0) (signs ω α ∘ e) (A ∘ e) t.val := by
  apply jacquetPolynomial_unique
  intro σ
  rw [siegel_partition_reorder hl hv hp ht hψ hω hz A α hα e he]
  exact (poly_eval (seriesParams hψ ω z σ) (signs ω α ∘ e) (A ∘ e) t.val).symm

theorem jacquetPolynomial_coeff_reorder (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e))
    (t : Fin (n+1)) (k : ℕ) :
    (jacquetPolynomial hl hv hp ht hψ hω A α hα t).coeff k =
      ∑ c ∈ domain (A ∘ e) t.val with level c t.val = k,
        Insertion.weight (seriesParams hψ ω z 0) (A ∘ e) (signs ω α ∘ e) c t.val := by
  have hu : (seriesParams hψ ω z 0).T = 1 := by simp [seriesParams]
  have heq : { seriesParams hψ ω z 0 with T := 1 } = seriesParams hψ ω z 0 := by
    rw [← hu]
  rw [jacquetPolynomial_partition hl hv hp ht hψ hω hz A α hα e he,poly_coeff_level,heq]

/-- All coefficients `[T^k]`, for every rank and every input order. -/
theorem jacquetPolynomial_coeff (t : Fin (n+1)) (k : ℕ) :
    (jacquetPolynomial hl hv hp ht hψ hω A α hα t).coeff k =
      ∑ c ∈ domain (A ∘ Tuple.sort A) t.val with level c t.val = k,
        Insertion.weight (seriesParams hψ ω z 0) (A ∘ Tuple.sort A) (signs ω α ∘ Tuple.sort A) c t.val :=
  jacquetPolynomial_coeff_reorder hl hv hp ht hψ hω hz A α hα (Tuple.sort A)
    (almostMonotone_of_monotone (Tuple.monotone_sort A)) t k

/-- In increasing order the labels stay unchanged. -/
theorem jacquetPolynomial_coeff_monotone (hA : Monotone A) (t : Fin (n+1)) (k : ℕ) :
    (jacquetPolynomial hl hv hp ht hψ hω A α hα t).coeff k =
      ∑ c ∈ domain A t.val with level c t.val = k,
        Insertion.weight (seriesParams hψ ω z 0) A (signs ω α) c t.val :=
  jacquetPolynomial_coeff_reorder hl hv hp ht hψ hω hz A α hα (Equiv.refl _)
    (almostMonotone_of_monotone hA) t k

theorem jacquetPolynomial_bounds (t : Fin (n+1)) :
    X^(n-t.val) ∣ jacquetPolynomial hl hv hp ht hψ hω A α hα t ∧
    (jacquetPolynomial hl hv hp ht hψ hω A α hα t).natDegree ≤ top (A ∘ Tuple.sort A) t.val := by
  rw [jacquetPolynomial_partition hl hv hp ht hψ hω hz A α hα (Tuple.sort A)
    (almostMonotone_of_monotone (Tuple.monotone_sort A))]
  refine ⟨poly_low _ _ _ _,?_⟩
  by_cases h : t.val < n
  · exact poly_bound_sorted _ _ h (Tuple.monotone_sort A)
  · apply poly_bound _ _ (R := (∑ i, A i) + 1) _ (by omega)
    intro i
    refine ⟨fun _ => Nat.succ_le_succ ?_, fun hi => ?_⟩
    · exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (Tuple.sort A i))
    · omega

end Local
end RamifiedSiegelSeries

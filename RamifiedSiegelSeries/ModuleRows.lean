module

public import RamifiedSiegelSeries.PartitionCoefficients
public import RamifiedSiegelSeries.ModuleClosure
public import RamifiedSiegelSeries.ModuleOrigin
import RamifiedSiegelSeries.MatrixLimitEquation

/-!
# Polynomial rows of diagonal forms

The variable X in Lean is the paper's T = q^(-s). The component numbered
t records the coefficient of the separate rank marker Y^(n-t).
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule
open Polynomial Matrix MeasureTheory
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F]

/-- Standard local data in all ranks. No assumptions about the series or their spans. -/
structure Datum (π : O) (F : Type*) [Field F] [Algebra O F] [MeasurableSpace F] where
  hp : Irreducible π
  ht : IsUnit (2:O)
  ψ : AddChar F ℂ
  hψ : ConductorZero π ψ
  ω : F → ℂ
  hω : TameQuadratic π ω
  hπ : (ω (algebraMap O F π))^2 = 1
  μ : ∀ n : ℕ, Measure (Sym2 (Fin n) → F)
  inv : ∀ n, (μ n).IsAddLeftInvariant
  hl : ∀ n, MeasurableSet (haarLattice O F n)
  hv : ∀ n, μ n (haarLattice O F n) = 1

namespace Datum
variable (D : Datum π F) {n : ℕ}

instance leftInv (n : ℕ) : (D.μ n).IsAddLeftInvariant := D.inv n

def q (π : O) [Finite (Level π 1)] : ℂ := Nat.card (Level π 1)

def G : ℂ :=
  let _ := Fintype.ofFinite (Level π 1)
  rankOneGauss D.hψ D.ω (-1)

theorem q_gt (hp : Irreducible π) : 1 < (Nat.card (Level π 1) : ℝ) := by
  exact_mod_cast residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)

theorem q_inj (hp : Irreducible π) : Function.Injective (fun i : ℕ => q π ^ i) := by
  intro i j e
  apply (show StrictMono (fun i : ℕ => (Nat.card (Level π 1) : ℝ)^i) from
    fun _ _ h => pow_lt_pow_right₀ (q_gt hp) h).injective
  apply Complex.ofReal_injective
  simpa [q] using e

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem q_ne (π : O) [Finite (Level π 1)] : q π ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

omit [IsFractionRing O F] [MeasurableAdd₂ F] in
theorem G_sq : D.G^2 = D.ω (-1) * q π := by
  let _ := Fintype.ofFinite (Level π 1)
  exact D.hω.gauss_sq D.hp D.hψ isUnit_one.neg

omit [IsFractionRing O F] [MeasurableAdd₂ F] in
theorem G_ne : D.G ≠ 0 := by
  have he := D.hω.2.2.1 _ (isUnit_one (M := O)).neg
  simp only [map_neg,map_one] at he
  have hw : D.ω (-1) ≠ 0 := fun e => by simp [e] at he
  exact fun h => (mul_ne_zero hw (q_ne π)) (by rw [← D.G_sq,h]; simp)

def row (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i)) : Row :=
  fun t => if h : t < n+1 then
    jacquetPolynomial (D.hl n) (D.hv n) D.hp D.ht D.hψ D.hω A α hα ⟨t,h⟩ else 0

variable (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))

theorem row_fin (t : Fin (n+1)) :
    D.row A α hα t.val =
    jacquetPolynomial (D.hl n) (D.hv n) D.hp D.ht D.hψ D.hω A α hα t := by
  simp [row,t.isLt]

theorem row_eval (t : Fin (n+1)) (σ : ℂ) :
    (D.row A α hα t.val).eval ((q π)^(-σ)) =
    uncenteredSeries π (D.μ n) D.ψ (diagonal (diagonalData π A α)) D.ω σ t := by
  rw [D.row_fin]
  exact jacquetPolynomial_eval _ _ _ _ _ _ _ _ _ _ _

theorem row_last : D.row A α hα n = 1 := by
  change D.row A α hα (Fin.last n).val = 1
  rw [D.row_fin]
  apply jacquetPolynomial_unique
  intro σ
  rw [eval_one, uncenteredSeries, siegelSeries_last (D.hl n) (D.hv n) D.hp D.hψ D.hω]

theorem row_supported : Supported n (D.row A α hα) := by
  intro t ht
  simp [row, show ¬t < n+1 by omega]

theorem row_low {z : ℂ} (hz : z^2 = q π) : Low n (D.row A α hα) := by
  intro t
  by_cases ht : t < n+1
  · simp only [row, dite_eq_left ht]
    exact (jacquetPolynomial_bounds (D.hl n) (D.hv n) D.hp D.ht D.hψ D.hω hz
      A α hα ⟨t,ht⟩).1
  · simp [row, ht]

def rows (n : ℕ) (S : (Fin n → ℕ) → Prop) : Set Row :=
  {v | ∃ (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i)), S A ∧ v = D.row A α hα}

def span (n : ℕ) := Submodule.span ℂ[X] (D.rows n (fun _ => True))
def small (n : ℕ) := Submodule.span ℂ[X] (D.rows n (fun A => ∀ i, A i ≤ 1))

theorem small_le (n : ℕ) : D.small n ≤ D.span n := by
  apply Submodule.span_mono
  rintro _ ⟨A,α,hα,_,rfl⟩
  exact ⟨A,α,hα,trivial,rfl⟩

theorem row_mem : D.row A α hα ∈ D.span n :=
  Submodule.subset_span (s := D.rows n _) ⟨A,α,hα,trivial,rfl⟩

theorem small_mem (ha : ∀ i, A i ≤ 1) : D.row A α hα ∈ D.small n :=
  Submodule.subset_span (s := D.rows n _) ⟨A,α,hα,ha,rfl⟩

theorem polynomial_ext (hp : Irreducible π) {P Q : ℂ[X]}
    (h : ∀ σ : ℂ, P.eval ((q π)^(-σ)) = Q.eval ((q π)^(-σ))) : P = Q := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (q_inj hp)).mono ?_
  rintro _ ⟨i,rfl⟩
  simpa only [Set.mem_ofPred_eq,neg_neg, Complex.cpow_natCast] using h (-(i:ℂ))

end Datum
end RamifiedSiegelSeries.Local.SiegelModule

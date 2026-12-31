module

public import RamifiedSiegelSeries.RankPolynomial
import RamifiedSiegelSeries.StablePolynomial

/-!
# The local polynomial in the uncentered parameter

Define the polynomial using only the local Jacquet integral. Uniqueness
follows by evaluating at negative integral exponents, which sample all
nonnegative powers of the residue cardinality.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Polynomial MeasureTheory
open scoped Classical

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))
    (t : Fin (n+1))

include hl hv hp ht hψ hω hα in
theorem exists_jacquetPolynomial :
    ∃ P : ℂ[X], ∀ σ : ℂ,
      uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
        P.eval ((Nat.card (Level π 1) : ℂ)^(-σ)) := by
  have hm (i : Fin n) : A i ≤ ∑ j, A j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hb : PolarBound π (∑ j, A j) (diagonal (diagonalData π A α)) :=
    PolarBound.diag_of_dvd ht (fun i =>
      (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hm i)) _))
  obtain ⟨P,_,_,he⟩ := siegelSeries_polynomial hl hv hp ht hψ hb hω t
  let q := (Nat.card (Level π 1) : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨P.comp (C (q^(((n:ℂ)+1)/2)) * X), fun σ => ?_⟩
  rw [uncenteredSeries, he, eval_comp, eval_mul, eval_C, eval_X, center,
    show -(σ - ((n:ℂ)+1)/2) = ((n:ℂ)+1)/2 + -σ by ring, Complex.cpow_add _ _ hq]

/-- Local polynomial at `T=q^(-σ)` for the standard section indexed by `t`. -/
def jacquetPolynomial : ℂ[X] :=
  (exists_jacquetPolynomial hl hv hp ht hψ hω A α hα t).choose

include hl hv hp ht hψ hω hα

theorem jacquetPolynomial_eval (σ : ℂ) :
    (jacquetPolynomial hl hv hp ht hψ hω A α hα t).eval
      ((Nat.card (Level π 1) : ℂ)^(-σ)) =
    uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t :=
  ((exists_jacquetPolynomial hl hv hp ht hψ hω A α hα t).choose_spec σ).symm

theorem jacquetPolynomial_unique (P : ℂ[X])
    (he : ∀ σ : ℂ, uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
      P.eval ((Nat.card (Level π 1) : ℂ)^(-σ))) :
    jacquetPolynomial hl hv hp ht hψ hω A α hα t = P := by
  let q := Nat.card (Level π 1)
  have hq : 1 < (q:ℝ) := by
    exact_mod_cast residue_card_gt_one (π := π)
      (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hi : Function.Injective (fun i : ℕ => (q:ℂ)^i) := by
    intro a b hab
    apply (show StrictMono (fun i : ℕ => (q:ℝ)^i) from fun _ _ h =>
      pow_lt_pow_right₀ hq h).injective
    apply Complex.ofReal_injective
    simpa using hab
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨i,rfl⟩
  have H := (jacquetPolynomial_eval hl hv hp ht hψ hω A α hα t (-(i:ℂ))).trans (he _)
  rw [neg_neg,Complex.cpow_natCast] at H
  exact H

end RamifiedSiegelSeries.Local

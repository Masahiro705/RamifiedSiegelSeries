module

public import RamifiedSiegelSeries.PartitionRecursion
public import RamifiedSiegelSeries.PartitionUnit
public import RamifiedSiegelSeries.PartitionSwap
public import RamifiedSiegelSeries.DegreeInitial
public import Mathlib.Data.Fin.Tuple.Sort
import RamifiedSiegelSeries.StablePolynomial

/-!
# The partition expansion of the local Jacquet integral

At a level strictly above the largest valuation the finite Fourier sum agrees
with the partition generating function. Extracting the coefficient of
`Y^(n-t)` recovers each standard section, with no condition on gaps or
multiplicities. A common permutation of valuations and units allows arbitrary
input order. The stable formula holds for every complex exponent, and on the
half-plane of absolute convergence it gives the original integral.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion Polynomial MeasureTheory
open scoped Classical ComplexOrder

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] {p : Params}

section Finite
variable [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)

include hp ht hχ hq hg hpi

theorem partition_generator (Y : ℂ) {A : Fin n → ℕ} {α : Fin n → O} {h : ℕ}
    (hA : AlmostMonotone A) (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h) :
    periodSum hψ (diagonal (diagonalData π A α)) (generator π χ Y n) (h+1) =
      generating p A (signs χ α) Y := by
  have hq' : 1 < p.q := by
    have hi := residue_card_gt_one (π := π)
      (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
    rw [hq]
    exact_mod_cast hi
  have hz : p.z ≠ 0 := fun h => (zero_lt_one.trans hq').ne' (by simp [Params.q,h])
  have hsq : (p.g^2)^2 = 1 := by
    have hn : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hs := hχ.2.2.1 _ (isUnit_one (M := O)).neg
    rw [map_neg,map_one] at hs
    have he : p.g = rankOneGauss hψ χ (-1) / p.z := by
      rw [← hg,mul_div_cancel_left₀ _ hz]
    rw [he,div_pow,hχ.gauss_sq hp hψ (isUnit_one (M := O)).neg,
      show p.z^2 = _ from hq,mul_div_cancel_right₀ _ hn,hs]
  exact periodSum_partition_of hp ht hψ hχ hq hg hpi
    (fun u hu => series_unit hq' u hu)
    (fun B u t a b hab ha hb hmax => series_swap p hz B u t a b hab ha hb hmax hsq)
    Y hA hα hm

theorem rankPolynomial_partition (A : Fin n → ℕ) (α : Fin n → O)
    (hα : ∀ i, IsUnit (α i)) (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e)) :
    rankPolynomial p A (signs χ α) =
      ∑ t : Fin (n+1), C (series p (A ∘ e) (signs χ α ∘ e) t.val) * X^(n-t.val) := by
  have hm (i : Fin n) : A i ≤ ∑ j, A j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply Polynomial.funext
  intro Y
  rw [rankPolynomial, rankPoly_eval,
    ← periodSum_recursion hp ht hψ hχ hq hg hpi Y _ hα hm le_rfl,
    periodSum_reorder hψ hχ (generator_ramified hp hχ Y _) _ e]
  refine (partition_generator hp ht hψ hχ hq hg hpi Y he
    (α := α ∘ e) (fun _ => hα _) (fun _ => hm _)).trans ?_
  simp only [generating,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem rankPolynomial_partition_coeff (A : Fin n → ℕ) (α : Fin n → O)
    (hα : ∀ i, IsUnit (α i)) (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e))
    (t : Fin (n+1)) :
    (rankPolynomial p A (signs χ α)).coeff (n-t.val) =
      series p (A ∘ e) (signs χ α ∘ e) t.val := by
  rw [rankPolynomial_partition hp ht hψ hχ hq hg hpi A α hα e he,finsetSum_coeff,
    sum_eq_single_of_mem t (mem_univ t),coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ hj
  rw [coeff_C_mul_X_pow,ite_eq_right]
  omega

theorem periodSum_partition {h : ℕ} (A : Fin n → ℕ) (α : Fin n → O)
    (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h)
    (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e)) (t : Fin (n+1)) :
    periodSum hψ (diagonal (diagonalData π A α)) (standardSection π χ t) (h+1) =
      series p (A ∘ e) (signs χ α ∘ e) t.val := by
  rw [periodSum_rank_coeff hp ht hψ hχ hq hg hpi A α hα hm,
    rankPolynomial_partition_coeff hp ht hψ hχ hq hg hpi A α hα e he]

end Finite

variable [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] {z : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))

include hl hv hp ht hω hz hα

theorem siegel_partition_reorder (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e))
    (σ : ℂ) (t : Fin (n+1)) :
    uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
      series (seriesParams hψ ω z σ) (A ∘ e) (signs ω α ∘ e) t.val := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let χ := centered π ω n (center n σ)
  let p := seriesParams hψ ω z σ
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) n (center n σ)
  have hu (u : O) (hu : IsUnit u) : χ (algebraMap O F u) = ω (algebraMap O F u) :=
    inducing_unit (inverseNorm_spec F hp) _ _ hu
  have hg : p.z * p.g = rankOneGauss hψ χ (-1) := by
    rw [rankOneGauss_eq (χ := ω) hp hψ hu]
    change z * (rankOneGauss hψ ω (-1) / z) = _
    exact mul_div_cancel₀ _ hz0
  have hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T := by
    dsimp only [χ]
    rw [centered_shift _ _ _ hψ.map_ne,(inverseNorm_spec F hp).2.2,Complex.ofReal_natCast,mul_inv]
    simp [p,seriesParams,Complex.cpow_neg]
  have hs : signs χ α = signs ω α := funext fun i => hu _ (hα i).neg
  rw [siegel_recursive hl hv hp ht hψ hω hz A α hα,← hs]
  exact rankPolynomial_partition_coeff hp ht hψ (χ := χ) hc (p := p) hz hg hpi A α hα e he t

/-- All standard sections for weakly increasing valuations. -/
theorem siegel_partition (hA : Monotone A) (σ : ℂ) (t : Fin (n+1)) :
    uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
      series (seriesParams hψ ω z σ) A (signs ω α) t.val :=
  siegel_partition_reorder hl hv hp ht hψ hω hz A α hα (Equiv.refl _)
    (almostMonotone_of_monotone hA) σ t

/-- With arbitrary input order the same sorting permutation acts on both vectors. -/
theorem siegel_partition_sorted (σ : ℂ) (t : Fin (n+1)) :
    uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
      series (seriesParams hψ ω z σ) (A ∘ Tuple.sort A) (signs ω α ∘ Tuple.sort A) t.val :=
  siegel_partition_reorder hl hv hp ht hψ hω hz A α hα (Tuple.sort A)
    (almostMonotone_of_monotone (Tuple.monotone_sort A)) σ t

theorem jacquet_partition [MeasurableMul₂ F] (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (σ : ℂ) (hr : (n : ℝ)*(n+1)/2 < σ.re) (t : Fin (n+1)) :
    Integrable (siegelIntegrand ψ (diagonal (diagonalData π A α))
      (fun X => sectionAt π ω (center n σ) t (bigCell X))) μ ∧
    ramifiedSeries μ ψ (diagonal (diagonalData π A α)) (sectionAt π ω (center n σ) t) =
      series (seriesParams hψ ω z σ) (A ∘ Tuple.sort A) (signs ω α ∘ Tuple.sort A) t.val := by
  have hr' : (n : ℝ)*(n+1)/2 < (center n σ).re + ((n : ℝ)+1)/2 := by
    simpa [center,Complex.div_ofNat_re] using hr
  have H := siegelSeries_integral hl hv hp hψ hω hsq hr' (diagonal (diagonalData π A α)) t
  exact ⟨H.1, H.2.symm.trans (siegel_partition_sorted hl hv hp ht hψ hω hz A α hα σ t)⟩

end RamifiedSiegelSeries.Local

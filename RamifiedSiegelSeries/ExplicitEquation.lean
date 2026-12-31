module

public import RamifiedSiegelSeries.CoreComparison
public import RamifiedSiegelSeries.FrickeScalar
public import RamifiedSiegelSeries.OrbitContinuity
public import RamifiedSiegelSeries.SpectralRegular

/-!
# Explicit matrix and scalar functional equations

No comparison, commutation, rationality, regularity or integrability
hypothesis is needed. In the convergence region the integral entries
are the original four terminating series, pointwise. The functional
equations hold globally as polynomial identities and meromorphic germs.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Polynomial MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β s : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))

include hl hv hp ht hω hsq hβ

theorem intertwiningMatrix_core (s : ℂ) (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2)
    (i j : Fin (n+1)) :
    (coreDen (Nat.card (Level π 1) : ℝ) β n).eval (spectralVar π s) *
      intertwiningMatrix π μ ω s i j =
        (coreMatrix (Nat.card (Level π 1) : ℝ) β n i j).eval (spectralVar π s) :=
  core_identity_of_continuousAt hl hv hp ht hω hsq hβ hs i j
    (intertwiningMatrix_continuousAt hl hv hp ht hω hsq hs i j)

/-- Identification on the whole absolute half-plane, including any
removable zeros of the auxiliary Hecke denominator. -/
theorem intertwiningMatrix_raw (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    intertwiningMatrix π μ ω s =
      rawMatrix (Nat.card (Level π 1) : ℝ) (spectralU π s) β n := by
  let q : ℝ := Nat.card (Level π 1)
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < q := by unfold q; exact_mod_cast hm
  have hz : spectralVar π s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hr : Full.Regular q (((spectralVar π s)^2)⁻¹*q/(q:ℂ)^n) n := by
    simpa only [q,Complex.ofReal_natCast,spectralVar] using spectral_regular hm hs
  obtain ⟨hd,hE⟩ := reversedCore_normalize hq hz hr β
  exact Matrix.ext fun i j => mul_left_cancel₀ hd
    ((intertwiningMatrix_core hl hv hp ht hω hsq hβ s hs i j).trans (hE i j))

theorem intertwiningMatrix_diagonalization
    (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    let q : ℝ := Nat.card (Level π 1)
    let u := spectralU π s
    (fullK q β n)⁻¹ * intertwiningMatrix π μ ω s * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullLambdaZero q u n * fullRatio q u n j) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hb : β ≠ 0 := by
    intro he
    exact div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by rw [← hβ,he]; simp)
  dsimp only
  rw [intertwiningMatrix_raw hl hv hp ht hω hsq hβ hs]
  apply raw_diagonalization_poch (by exact_mod_cast hm) hb (spectralU_ne_zero _ _)
  · simpa only [spectralU, spectralVar,Complex.ofReal_natCast] using spectral_regular hm hs
  · intro j
    simpa only [spectralU, spectralVar,Complex.ofReal_natCast] using spectral_denominator hm hs j

variable [MeasurableNeg F] [MeasurableSingletonClass F]
    {ψ : AddChar F ℂ} {T : Matrix (Fin n) (Fin n) O}
    (hn : 0 < n) (hψ : ConductorZero π ψ) (hT : (T+Tᵀ).det ≠ 0)
include hn hψ hT

/-- A common denominator of degree at most twice the integer part of n/2,
with an identity even at its zeros. -/
theorem siegel_explicit_polynomial :
    let q : ℝ := Nat.card (Level π 1)
    coreDen q β n ≠ 0 ∧ (coreDen q β n).natDegree ≤ n/2 * 2 ∧
      ∃ h, PolarBound π h T ∧
        PolynomialEquation π μ ψ T ω h (coreDen q β n) (coreMatrix q β n) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  obtain ⟨h,hb⟩ := exists_polarBound hp hT
  exact ⟨coreDen_ne (by exact_mod_cast hm) β n,coreMatrix_degree _ _ _ 0 (Fin.last n),
    h,hb,polynomial_functional_equation hl hv hp ht hψ hω hsq hn hb
      (intertwiningMatrix_core hl hv hp ht hω hsq hβ)⟩

/-- The explicit functional equation in every q-Krawtchouk channel,
simultaneously with the matrix equation and the product of local factors. -/
theorem siegel_scalar_equation : ScalarEquation π μ ψ T ω β :=
  siegel_scalar_of_entryTest hl hv hp ht hω hsq hn hψ hT hβ
    (intertwiningMatrix_entryTest hl hv hp ht hω hsq hβ)

end RamifiedSiegelSeries.Local

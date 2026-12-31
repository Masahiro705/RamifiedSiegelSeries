module

public import RamifiedSiegelSeries.HeckeRational
public import RamifiedSiegelSeries.MatrixLimitMeromorphic
public import RamifiedSiegelSeries.MatrixLimitEdge
public import RamifiedSiegelSeries.QuadraticExists
public import RamifiedSiegelSeries.CharacterExists

/-!
# Functional equation of the ramified Siegel series

* `siegel_functional_equation` supplies the common polynomial matrix, its
  normalization and the reflected row identity for all characters and indices.
* `siegel_meromorphic_equation` specializes it to any nondegenerate coefficient
  and gives agreement with the actual integrals on the absolute half-plane.
* `siegel_equation_integral` computes both sides there, including the local
  coefficient, without an auxiliary measure.

All three statements are unconditional in the spectral data: no continuation,
entry formula, convergence, choice of sections or functional identity is assumed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix Polynomial

variable {n h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]

/-- Equality with the trace convention used for the Fourier character. -/
theorem pair_trace (C : Matrix (Fin n) (Fin n) F) (Y : Sym n F) :
    pair C Y.val = (C * Y.val).trace := by
  simp only [pair, trace, diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (C i j * ·) (Y.property.apply j i)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ψ : AddChar F ℂ} {ω : F → ℂ} {T : Matrix (Fin n) (Fin n) O}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (hn : 0 < n)
include hl hv hp ht hω hsq hn

/-- One and the same nonzero denominator and polynomial matrix work
simultaneously for all Fourier coefficients and additive characters. -/
theorem siegel_functional_equation :
    ∃ (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]),
      D ≠ 0 ∧ P 0 (Fin.last n) = D ∧
      (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
        D.eval (spectralVar π s) * intertwiningMatrix π μ ω s i j =
          (P i j).eval (spectralVar π s)) ∧
      ∀ ψ : AddChar F ℂ, ConductorZero π ψ →
        ∀ (T : Matrix (Fin n) (Fin n) O) (h : ℕ), PolarBound π h T →
          PolynomialEquation π μ ψ T ω h D P ∧ MeromorphicEquation π μ ψ T ω D := by
  obtain ⟨D,P,hD,hM⟩ := intertwiningMatrix_rational hl hv hp ht hω hsq
  refine ⟨D,P,hD,polynomialMatrix_edge hl hv hp hω hM,hM,fun ψ hψ T h hb => ?_⟩
  have H := polynomial_functional_equation hl hv hp ht hψ hω hsq hn hb hM
  exact ⟨H,meromorphic_functional_equation hp hD hM H⟩

/-- The nondegenerate case has no cutoff hypothesis. -/
theorem siegel_meromorphic_equation (hψ : ConductorZero π ψ) (hT : (T+Tᵀ).det ≠ 0) :
    ∃ D : ℂ[X], D ≠ 0 ∧ MeromorphicEquation π μ ψ T ω D := by
  obtain ⟨h,hb⟩ := exists_polarBound hp hT
  obtain ⟨D,_,hD,_,_,H⟩ := siegel_functional_equation hl hv hp ht hω hsq hn
  exact ⟨D,hD,(H ψ hψ T h hb).2⟩

/-- For a nondegenerate index the determinant integral, the matrix
entries and the input Fourier integrals are all absolutely convergent.
The reflected series is its stabilized (entire) value. -/
theorem siegel_equation_integral (hψ : ConductorZero π ψ) (hb : PolarBound π h T)
    {s : ℂ} (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    Integrable (fun y => gammaKernel π (h+1) ψ T (centered π ω n s)
      ((symEntryEquiv n F).symm y)) μ ∧
    (∀ i j : Fin (n+1), Integrable (intertwiningKernel (sectionAt π ω s j)
      ((weyl O i).map (algebraMap O F))) μ) ∧
    (∀ j : Fin (n+1), Integrable (siegelIntegrand ψ T (fun X => sectionAt π ω s j (bigCell X))) μ) ∧
    ∀ j : Fin (n+1), ∑ i, intertwiningMatrix π μ ω s i j * siegelSeries π μ ψ T ω (-s) i =
      gammaIntegral π (h+1) μ ψ T (centered π ω n s) *
        ramifiedSeries μ ψ T (sectionAt π ω s j) := by
  obtain ⟨ν,hν,h0,hne⟩ := exists_scalar_measure hp hn hl hv
  obtain ⟨hi,hg⟩ := localCoefficient_integral hl hv hp ht hψ hω hsq hr ν hb
  refine ⟨hi,intertwiningMatrix_integrable hl hv hp hω hsq hr,
    fun j => (siegelSeries_integral hl hv hp hψ hω hsq hr T j).1,fun j => ?_⟩
  rw [functional_equation hl hv hp ht hψ hω hsq hr ν (hb.det_ne_zero hp.ne_zero),
    hg, (siegelSeries_integral hl hv hp hψ hω hsq hr T j).2]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.SeriesPolynomialTwist
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Entire continuation of the ramified Siegel series

The stabilized integral gives the unique entire continuation of the
original integral on the right half-plane. No regularity of the chosen
family of normalized standard sections is needed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial MeasureTheory Filter
open scoped Topology

theorem analyticAt_eval_neg_cpow (P : ℂ[X]) {q : ℂ} (hq : q ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => P.eval (q ^ (-z))) s := by
  have he : AnalyticAt ℂ (fun z : ℂ => q ^ (-z)) s := by
    simp_rw [Complex.cpow_def_of_ne_zero hq]
    exact (analyticAt_const.mul analyticAt_id.neg).cexp'
  exact he.aeval_polynomial P

variable {n h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] {m : F → ℝ} {ω : F → ℂ} {T : Matrix (Fin n) (Fin n) O}
    [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {t : Fin (n+1)} {f : ℂ → Block n F → ℂ}

/-- Entire dependence on the centered parameter, including twists outside
the half-plane of convergence. -/
theorem stableSeries_entire [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h T) (hm : InverseNorm π m) (hω : TameQuadratic π ω)
    (hf : ∀ s : ℂ, StandardSection π (inducing ω m n s) t (f s)) :
    AnalyticOnNhd ℂ (fun s => stableSeries π μ ψ T (f s)) Set.univ := by
  obtain ⟨P,_,_,H⟩ := stableSeries_inducing_polynomial hl hv hp ht hψ hb hm hω t
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp_rw [fun s => H s _ (hf s)]
  exact fun s _ => analyticAt_eval_neg_cpow P hq s

/-- Uniqueness among entire functions agreeing with the Haar integral
on the right half-plane. -/
theorem stableSeries_continuation_unique [MeasurableAdd₂ F] [MeasurableMul₂ F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h T) (hm : InverseNorm π m) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hf : ∀ s : ℂ, StandardSection π (inducing ω m n s) t (f s))
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hgi : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      G s = ramifiedSeries μ ψ T (f s)) :
    G = fun s => stableSeries π μ ψ T (f s) := by
  let x := (n : ℝ)*(n+1)/2
  have hs : ∀ᶠ s : ℂ in 𝓝 (x:ℂ), x < s.re + ((n : ℝ)+1)/2 := by
    apply (Complex.continuous_re.continuousAt.add_const (((n : ℝ)+1)/2)).eventually
      (lt_mem_nhds ?_)
    simp only [Complex.ofReal_re, lt_add_iff_pos_right]
    positivity
  apply hG.eq_of_eventuallyEq (stableSeries_entire hl hv hp ht hψ hb hm hω hf) (z₀ := x)
  exact hs.mono fun s hr => (hgi s hr).trans
    (stableSeries_inducing_eq_integral hl hv hp hψ hm hω hsq (hf s) hr T).symm

end RamifiedSiegelSeries.Local

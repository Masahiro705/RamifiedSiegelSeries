module

public import RamifiedSiegelSeries.ExplicitEquation

/-! # A finite formula for the scalar in every eigenchannel

The last Weyl section has Siegel series one. Its column therefore gives
the local coefficient from the reflected finite Fourier sums at level
h+1, with no division by a Siegel series.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Filter
open scoped Topology Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n h : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {ψ : AddChar F ℂ}

def finiteGamma (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (β s : ℂ) (h : ℕ) : ℂ :=
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1))
  ∑ i, rawMatrix (Nat.card (Level π 1) : ℝ) (spectralU π s) β n i (Fin.last n) *
    periodSum hψ T (sectionAt π ω (-s) i) (h+1)

variable [MeasurableSpace F] [MeasurableAdd₂ F] {μ : Measure (Sym2 (Fin n) → F)}
    [μ.IsAddLeftInvariant] {ω : F → ℂ} {β s : ℂ} {T : Matrix (Fin n) (Fin n) O}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ)) (hn : 0 < n)
    (hψ : ConductorZero π ψ) (hb : PolarBound π h T)

include hl hv hp ht hω hψ hb

theorem siegelSeries_eq_periodSum (s : ℂ) (i : Fin (n+1)) :
    let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1))
    siegelSeries π μ ψ T ω s i = periodSum hψ T (sectionAt π ω s i) (h+1) := by
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1))
  have hf := (sectionAt_standard hp hω s i).1.toSiegel
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
  rw [siegelSeries, ← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1)
    hf.cellLaws hb he (h+1) (by simp [cutoff])]
  exact truncatedSeries_eq hl hv hψ T hf.mul_unipotent

theorem finiteGamma_eq_last_column (β s : ℂ) :
    finiteGamma hp hψ T ω β s h =
      ∑ i, rawMatrix (Nat.card (Level π 1) : ℝ) (spectralU π s) β n i (Fin.last n) *
        siegelSeries π μ ψ T ω (-s) i := by
  unfold finiteGamma
  simp_rw [siegelSeries_eq_periodSum hl hv hp ht hω hψ hb]

variable [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
include hsq hβ hn

theorem gammaIntegral_eq_finite
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    gammaIntegral π (h+1) μ ψ T (centered π ω n s) = finiteGamma hp hψ T ω β s h := by
  obtain ⟨ν,hν,hν',hν''⟩ := exists_scalar_measure hp hn hl hv
  have he := functional_equation hl hv hp ht hψ hω hsq hr ν
    (hb.det_ne_zero hp.ne_zero) (Fin.last n)
  rw [intertwiningMatrix_raw hl hv hp ht hω hsq hβ hr,
    siegelSeries_last hl hv hp hψ hω, mul_one,
    (localCoefficient_integral hl hv hp ht hψ hω hsq hr ν hb).2] at he
  exact he.symm.trans (finiteGamma_eq_last_column hl hv hp ht hω hψ hb β s).symm

theorem finite_scalar_equation (s : ℂ) :
    let q : ℝ := Nat.card (Level π 1)
    ∀ᶠ t in 𝓝[≠] s, ∀ j : Fin (n+1),
      β^n * fullLambdaZero q (spectralU π t) n * fullRatio q (spectralU π t) n j.val *
        krawtchoukSeries π μ ψ T ω β (-t) j =
          finiteGamma hp hψ T ω β t h * krawtchoukSeries π μ ψ T ω β t j := by
  obtain ⟨γ,_,_,he⟩ := siegel_scalar_equation hl hv hp ht hω hsq hβ hn hψ
    (hb.det_ne_zero hp.ne_zero)
  dsimp only
  filter_upwards [he s] with t ht'
  have hg := ht'.1 (Pi.single (Fin.last n) 1)
  have hc : (∑ j, (Pi.single (Fin.last n) 1 : CVec n) j * siegelSeries π μ ψ T ω t j) = 1 := by
    simp [Pi.single_apply, ite_mul, siegelSeries_last hl hv hp hψ hω]
  rw [hc, mul_one, mulVec_single_one] at hg
  intro j
  rw [finiteGamma_eq_last_column hl hv hp ht hω hψ hb]
  exact (ht'.2.1 j).trans (congrArg (· * krawtchoukSeries π μ ψ T ω β t j) hg.symm)

end RamifiedSiegelSeries.Local

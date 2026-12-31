module

public import RamifiedSiegelSeries.TrivialOpenCell
public import RamifiedSiegelSeries.MatrixLimitEquation

/-!
# Integral functional equation for the trivial character

The matrix, the determinant kernel and the Jacquet integral are
independent integrals. The reflected vector uses stabilization.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {n h : ℕ} {s : ℂ} [MeasurableSpace F]

variable {ψ : AddChar F ℂ} {C : Matrix (Fin n) (Fin n) O}
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

variable [MeasurableAdd₂ F] [MeasurableMul₂ F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2)

include hl hv hp hr

theorem intertwiningMatrix_integrable (i j : Fin (n+1)) :
    Integrable (intertwiningKernel (sectionAt π 1 s j) ((weyl O i).map (algebraMap O F))) μ :=
  (standard F hp s j).integrable_weyl hl hv hp
    (unitParameter F hp n s)
    (absolute F hp hr) i

include hψ

theorem siegelSeries_integral (C : Matrix (Fin n) (Fin n) O) (j : Fin (n+1)) :
    Integrable (siegelIntegrand ψ C (fun X => sectionAt π 1 s j (bigCell X))) μ ∧
    siegelSeries π μ ψ C 1 s j = ramifiedSeries μ ψ C (sectionAt π 1 s j) := by
  have hi := (standard F hp s j).integrable hl hv hp
    (unitParameter F hp n s)
    (absolute F hp hr) hψ C
  exact ⟨hi, stableSeries_eq_integral hl hp hi⟩

variable [MeasurableNeg F] [MeasurableSingletonClass F]
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
include ht ν

theorem localCoefficient_integral (hb : PolarBound π h C) :
    Integrable (fun y => gammaKernel π (h+1) ψ C (centered π 1 n s)
      ((symEntryEquiv n F).symm y)) μ ∧
    localCoefficient π μ ψ C 1 s = gammaIntegral π (h+1) μ ψ C (centered π 1 n s) := by
  have H := unitParameter F hp n s
  have hu (a : O) (ha : IsUnit a) : centered π (1 : F → ℂ) n s (algebraMap O F a)^2 = 1 := by
    rw [unit hp n s ha,one_pow]
  have R := absolute F hp hr
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
  have hd : cutoff h 1 0 ≤ h+1 := by simp [cutoff]
  exact ⟨gammaKernel_integrable ν hl hv hp H R (tame F hp n s) hu hψ hb he hd,
    (gammaIntegral_eq_longSection ν hl hv hp H R (tame F hp n s) hu hψ hb he hd).symm⟩

/-- The ramified Siegel series functional equation, in every degree.
Matrices act on columns of section coefficients, so the Fourier vector is a row. -/
theorem functional_equation (hn : (C+Cᵀ).det ≠ 0) (j : Fin (n+1)) :
    ∑ i, intertwiningMatrix π μ 1 s i j * siegelSeries π μ ψ C 1 (-s) i =
      localCoefficient π μ ψ C 1 s * siegelSeries π μ ψ C 1 s j := by
  obtain ⟨k,hb⟩ := exists_polarBound hp hn
  have hm := inverseNorm_spec F hp
  have H := unitParameter F hp n s
  have hu (a : O) (ha : IsUnit a) : centered π (1 : F → ℂ) n s (algebraMap O F a)^2 = 1 := by
    rw [unit hp n s ha,one_pow]
  have R := absolute F hp hr
  have he : (2:O) ∣ π^0 ∨ k ≤ 0 := Or.inl ht.dvd
  have hd : cutoff k 1 0 ≤ k+1 := by simp [cutoff]
  have hg := gammaIntegral_eq_longSection ν hl hv hp H R (tame F hp n s) hu hψ hb he hd
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  have hsec := ((standard F hp s j).1).intertwiner_section hp (by decide) hl hv hm
    (dual F hp n s) (fun a ha => by rw [unit hp n (-s) ha,unit hp n s ha])
  have hu' (a : O) (ha : IsUnit a) : centered π (1 : F → ℂ) n (-s) (algebraMap O F a)^2 = 1 := by
    rw [unit hp n (-s) ha,one_pow]
  exact (stableSeries_expansion hl hv hp ht hψ hb hu' hsec (standard F hp (-s))).symm.trans
    ((stable_functional_equation ν hl hv hp hψ (by decide) (standard F hp s j).1 hb he hd
      ((standard F hp s j).converges hl hv hp H R _)).trans
        (congrArg (· * siegelSeries π μ ψ C 1 s j) hg))

omit ν in
/-- For a nondegenerate index the determinant integral, the matrix
entries and the input Fourier integrals are all absolutely convergent.
The reflected series is its stabilized (entire) value. -/
theorem siegel_equation_integral (hn : 0 < n) (hb : PolarBound π h C) :
    Integrable (fun y => gammaKernel π (h+1) ψ C (centered π 1 n s)
      ((symEntryEquiv n F).symm y)) μ ∧
    (∀ i j : Fin (n+1), Integrable (intertwiningKernel (sectionAt π 1 s j)
      ((weyl O i).map (algebraMap O F))) μ) ∧
    (∀ j : Fin (n+1), Integrable (siegelIntegrand ψ C (fun X => sectionAt π 1 s j (bigCell X))) μ) ∧
    ∀ j : Fin (n+1), ∑ i, intertwiningMatrix π μ 1 s i j * siegelSeries π μ ψ C 1 (-s) i =
      gammaIntegral π (h+1) μ ψ C (centered π 1 n s) *
        ramifiedSeries μ ψ C (sectionAt π 1 s j) := by
  obtain ⟨ν,hν,h0,hne⟩ := exists_scalar_measure hp hn hl hv
  obtain ⟨hi,hg⟩ := localCoefficient_integral hl hv hp ht hψ hr ν hb
  refine ⟨hi,intertwiningMatrix_integrable hl hv hp hr,
    fun j => (siegelSeries_integral hl hv hp hψ hr C j).1,fun j => ?_⟩
  rw [functional_equation hl hv hp ht hψ hr ν (hb.det_ne_zero hp.ne_zero),
    hg, (siegelSeries_integral hl hv hp hψ hr C j).2]

end RamifiedSiegelSeries.Local.Trivial

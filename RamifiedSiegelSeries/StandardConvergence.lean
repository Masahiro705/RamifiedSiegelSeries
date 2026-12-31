module

public import RamifiedSiegelSeries.DeterminantBound
public import RamifiedSiegelSeries.HaarConvergence
public import RamifiedSiegelSeries.StableEquation

/-!
# Absolute convergence and the functional equation for the standard sections

Only the double coset support, transformation laws and the bound on
the inducing parameter enter the estimates. No growth assumption is
made on the section itself or on any integral.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix

variable {n d h e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {t : Fin (n+1)} {ψ : AddChar F ℂ}
    {C : Matrix (Fin n) (Fin n) O} [IsDomain O] [IsFractionRing O F]
    [IsDiscreteValuationRing O] [Finite (Level π 1)]

omit [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] in
theorem AbsoluteRegion.geometric (hr : AbsoluteRegion π n χ) :
    ‖χ (algebraMap O F π)‖⁻¹ * (Nat.card (Level π 1) : ℝ)^(n*(n+1)/2) < 1 := by
  rw [inv_mul_lt_iff₀ (lt_of_lt_of_le zero_lt_one hr.one_le), mul_one]
  exact hr

theorem StandardSection.shell (hf : StandardSection π χ t f)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ) :
    ShellBound π (fun y => f (bigCell ((symEntryEquiv n F).symm y))) := by
  refine ⟨1, ‖χ (algebraMap O F π)‖⁻¹, zero_le_one, inv_nonneg.mpr (norm_nonneg _),
    hr.geometric, fun r y _ hy => ?_⟩
  dsimp only
  by_cases hz : f (bigCell ((symEntryEquiv n F).symm y)) = 0
  · rw [hz, norm_zero]
    positivity
  obtain ⟨D,B,E,hB,hE,hn⟩ := hf.bottom hm hz
  obtain ⟨k,hk,u,hu⟩ := denominator_det (d := 0) hp hy D B E
    (by rw [pow_zero, one_smul]; exact hB.symm)
    (by rw [pow_zero, one_smul]; exact hE.symm)
  rw [hn]
  simpa using hm.det_bound hf.1.char_one hr.one_le hu hk

theorem StandardSection.shell_translate (hf : StandardSection π χ t f)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (d : ℕ) (A : Sym n O) :
    ShellBound π (intertwiningKernel f (bigCell (fractionSym F π d A))) := by
  let ι := algebraMap O F
  have hnπ : ι π ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective O F)).mpr hp.ne_zero
  refine ⟨‖χ (ι π)‖^(d*n), ‖χ (ι π)‖⁻¹, pow_nonneg (norm_nonneg _) _,
    inv_nonneg.mpr (norm_nonneg _), hr.geometric, fun r y _ hy => ?_⟩
  let Y := (symEntryEquiv n F).symm y
  let X := fractionSym F π d A
  change ‖f (bigCell Y * bigCell X)‖ ≤ _
  by_cases hz : f (bigCell Y * bigCell X) = 0
  · rw [hz, norm_zero]
    positivity
  obtain ⟨D,B,E,hB,hE,hn⟩ := hf.bottom hm hz
  have hB' : Y.val = D * B.map ι := by
    simp only [bigCell, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add]
      at hB
    exact hB
  have hE' : -1 + Y.val * X.val = D * E.map ι := by
    simp only [bigCell, fromBlocks_multiply, Matrix.one_mul] at hE
    exact hE
  have hA : ι π ^ d • X.val = A.val.map ι :=
    smul_inv_smul₀ (pow_ne_zero d hnπ) _
  have h₁ : D * (B * A.val - π^d • E).map ι = ι π ^ d • (1 : Matrix (Fin n) (Fin n) F) := by
    rw [Matrix.map_sub _ (map_sub ι), Matrix.map_mul, map_smul_algebra, map_pow, Matrix.mul_sub,
      ← Matrix.mul_assoc, ← hB', Matrix.mul_smul, ← hE', ← hA, Matrix.mul_smul, ← smul_sub]
    rw [add_comm (-1), sub_add_cancel_left, neg_neg]
  have h₂ : D * (π^d • B).map ι = ι π ^ d • Y.val := by
    rw [map_smul_algebra, map_pow, Matrix.mul_smul, ← hB']
  obtain ⟨k,hk,u,hu⟩ := denominator_det hp hy D _ _ h₁ h₂
  rw [hn]
  exact hm.det_bound hf.1.char_one hr.one_le hu hk

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem StandardSection.converges (hf : StandardSection π χ t f)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (d : ℕ) : ConvergesAt π d μ f := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  exact fun X => intertwiningKernel_integrable hl hv (denominator_of_dvr F hp) hp.ne_zero hf.1
    (symRep π d X) (hf.shell_translate hp hm hr d _)

theorem StandardSection.integrable (hf : StandardSection π χ t f)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (hψ : ConductorZero π ψ) (C : Matrix (Fin n) (Fin n) O) :
    Integrable (siegelIntegrand ψ C (fun X => f (bigCell X))) μ := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  exact siegelIntegrand_integrable hl hv (denominator_of_dvr F hp) hψ hf.1 C (hf.shell hp hm hr)

variable [MeasurableNeg F] [MeasurableSingletonClass F]

/-- The functional equation for the ramified Siegel series attached to any
standard section in any degree, on an explicit right half-plane. -/
theorem StandardSection.functional_equation (hf : StandardSection π χ t f)
    (ν : Measure F) [SFinite ν] [NullSingletonClass ν] [NeZero ν]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (hψ : ConductorZero π ψ) (hb : PolarBound π h C)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : cutoff h 1 e ≤ d) :
    stableSeries π μ ψ C (intertwiner μ f) =
      gammaIntegral π d μ ψ C χ * ramifiedSeries μ ψ C f :=
  ramified_functional_equation ν hl hv hp hψ (by decide : 0 < 1) hf.1 hb he hd
    (hf.converges hl hv hp hm hr d) (hf.integrable hl hv hp hm hr hψ C)

end RamifiedSiegelSeries.Local

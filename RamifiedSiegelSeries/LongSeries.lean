module

public import RamifiedSiegelSeries.LongSection
public import RamifiedSiegelSeries.StandardOperator

/-!
# Normalization of the long Weyl section

For integral coefficients and an additive character trivial on the
integers, the whole integrand is exactly the characteristic function of
the integral lattice. There is no restriction on the complex parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {ψ : AddChar F ℂ}

theorem longSection_integrand (h1 : χ 1 = 1) (hψ : ConductorZero π ψ)
    (C : Matrix (Fin n) (Fin n) O) :
    siegelIntegrand ψ C (fun X => longSection O χ (bigCell X)) =
      (haarLattice O F n).indicator (fun _ => (1 : ℂ)) := by
  classical
  funext x
  simp only [siegelIntegrand, longSection_bigCell _ h1, Equiv.apply_symm_apply]
  by_cases hx : x ∈ haarLattice O F n
  · rw [ite_eq_left hx, Set.indicator_of_mem hx, one_mul]
    choose a ha using (show ∀ p, ∃ a : O, algebraMap O F a = x p from hx)
    let A := ((symEntryEquiv n O).symm a).val
    have hA : A.map (algebraMap O F) = ((symEntryEquiv n F).symm x).val :=
      Matrix.ext fun i j => ha s(i,j)
    have hp : pair (C.map (algebraMap O F)) (A.map (algebraMap O F)) =
        algebraMap O F (pair C A) := by
      simp only [pair, map_sum, Matrix.map_apply, map_mul]
    rw [← hA, hp, ← map_neg, hψ.1]
  · rw [ite_eq_right hx, Set.indicator_of_notMem hx, zero_mul]

variable [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}

theorem longSection_ramifiedSeries (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (h1 : χ 1 = 1) (hψ : ConductorZero π ψ)
    (C : Matrix (Fin n) (Fin n) O) :
    ramifiedSeries μ ψ C (longSection O χ) = 1 := by
  unfold ramifiedSeries
  rw [longSection_integrand h1 hψ, integral_indicator hl, setIntegral_const,
    measureReal_def, hv, ENNReal.toReal_one, one_smul]

theorem longSection_truncatedSeries (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (h1 : χ 1 = 1) (hψ : ConductorZero π ψ)
    (C : Matrix (Fin n) (Fin n) O) (r : ℕ) :
    truncatedSeries π r μ ψ C (longSection O χ) = 1 := by
  have hs : haarLattice O F n ⊆ haarBall F π r n := by
    intro x hx i
    obtain ⟨a, ha⟩ := hx i
    exact ⟨π^r * a, by rw [map_mul, map_pow, ha]⟩
  unfold truncatedSeries siegelIntegral
  rw [longSection_integrand h1 hψ, setIntegral_indicator hl, Set.inter_eq_right.mpr hs,
    setIntegral_const, measureReal_def, hv, ENNReal.toReal_one, one_smul]

theorem longSection_periodSum [MeasurableAdd F] [μ.IsAddLeftInvariant]
    [IsDomain O] [IsFractionRing O F] [IsLocalRing O] (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hψ : ConductorZero π ψ)
    (hnu : ¬IsUnit π) (hm : UnitParameter O χ)
    (htr : ∀ a : O, π ∣ a-1 → χ (algebraMap O F a) = 1)
    (hq : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1)
    (C : Matrix (Fin n) (Fin n) O) (r : ℕ) [Fintype (Level π r)] [DecidableEq (Level π r)] :
    periodSum hψ C (longSection O χ) r = 1 := by
  have hf := longSection_ramified n hnu hm htr hq
  rw [← truncatedSeries_eq hl hv hψ C hf.toSiegel.mul_unipotent]
  exact longSection_truncatedSeries hl hv hf.char_one hψ _ _

end RamifiedSiegelSeries.Local

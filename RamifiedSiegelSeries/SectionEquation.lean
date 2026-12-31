module

public import RamifiedSiegelSeries.SiegelMeromorphic

/-!
# The operator identity for an arbitrary ramified section

The input is any function with the two transformation laws, with no
support, convergence or expansion hypothesis. On the symplectic group
its values are determined by the n+1 Weyl evaluations.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {s : ℂ} {f : Block n F → ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)

include hl hv hp ht hω hsq

theorem intertwiner_expansion (s : ℂ) (j : Fin (n+1)) {g : Block n F}
    (hg : g ∈ symplecticGroup (Fin n) F) :
    intertwiner μ (sectionAt π ω s j) g =
      ∑ i, intertwiningMatrix π μ ω s i j * sectionAt π ω (-s) i g := by
  let _ : ∀ r, Fintype (Level π r) := fun r => @Fintype.ofFinite _ (level_finite hp.ne_zero r)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  have hm := inverseNorm_spec F hp
  have hs := (sectionAt_standard hp hω s j).1.intertwiner_section hp (by decide) hl hv hm
    (hω.inducing_dual hp hm hsq n s)
    (fun a ha => by rw [inducing_unit hm n (-s) ha, centered, inducing_unit hm n s ha])
  exact weyl_expansion hp ht (hω.inducing_tame hp hm n (-s)) hs
    (sectionAt_standard hp hω (-s)) hg

variable (hf : RamifiedSection π 1 (centered π ω n s) f)
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2)
include hf hr

theorem RamifiedSection.absolute (d : ℕ) {ψ : AddChar F ℂ} (hψ : ConductorZero π ψ)
    (T : Matrix (Fin n) (Fin n) O) :
    ConvergesAt π d μ f ∧ Integrable (siegelIntegrand ψ T (fun X => f (bigCell X))) μ := by
  have hm := inverseNorm_spec F hp
  have H := hω.inducing_tame hp hm n s
  have R := hω.inducing_absolute hp hm hsq hr
  have he := fun {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) =>
    weyl_expansion hp ht H hf (sectionAt_standard hp hω s) hg
  constructor
  · intro X
    have hi := integrable_finsetSum (μ := μ) Finset.univ (fun j _ =>
      (((sectionAt_standard hp hω s j).converges hl hv hp H.unitParameter R d) X).const_mul
        (weylValue O f j))
    exact hi.congr (Filter.Eventually.of_forall fun y =>
      (he (mul_mem (long_bigCell_mem _) (long_bigCell_mem _))).symm)
  · have hi := integrable_finsetSum (μ := μ) Finset.univ (fun j _ =>
      ((sectionAt_standard hp hω s j).integrable hl hv hp H.unitParameter R hψ T).const_mul
        (weylValue O f j))
    refine hi.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [siegelIntegrand, he (long_bigCell_mem _), Finset.sum_mul, mul_assoc]

theorem RamifiedSection.functional_equation [MeasurableNeg F] [MeasurableSingletonClass F]
    (hn : 0 < n) {ψ : AddChar F ℂ} (hψ : ConductorZero π ψ)
    {T : Matrix (Fin n) (Fin n) O} (hT : (T+Tᵀ).det ≠ 0) :
    stableSeries π μ ψ T (intertwiner μ f) =
      localCoefficient π μ ψ T ω s * ramifiedSeries μ ψ T f := by
  obtain ⟨ν,hν,h0,hne⟩ := exists_scalar_measure hp hn hl hv
  obtain ⟨h,hb⟩ := exists_polarBound hp hT
  obtain ⟨hi,ha⟩ := RamifiedSection.absolute hl hv hp ht hω hsq hf hr (h+1) hψ T
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
  have hd : cutoff h 1 0 ≤ h+1 := by simp [cutoff]
  rw [(localCoefficient_integral hl hv hp ht hψ hω hsq hr ν hb).2]
  exact ramified_functional_equation ν hl hv hp hψ (by decide) hf hb he hd hi ha

end RamifiedSiegelSeries.Local

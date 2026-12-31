module

public import RamifiedSiegelSeries.SectionEquation

/-!
# Reflection in the exponent on the upper-left determinant

With σ the full exponent (including the modulus), the centered
parameter is σ − (n+1)/2, and reflection is σ ↦ n+1−σ.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix Filter
open scoped Topology

def center (n : ℕ) (σ : ℂ) := σ - ((n:ℂ)+1)/2

theorem center_reflect (n : ℕ) (σ : ℂ) : center n (n+1-σ) = -center n σ := by
  unfold center
  ring

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {ω : F → ℂ}

theorem centered_shift (π : O) [Finite (Level π 1)] (n : ℕ) (σ : ℂ) {x : F} (hx : x ≠ 0) :
    centered π ω n (center n σ) x = ω x * (inverseNorm π F x : ℂ) ^ σ := by
  rw [centered,inducing,ite_eq_right hx,center,sub_add_cancel]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    [MeasurableNeg F] [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

def uncenteredSeries (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (σ : ℂ) : CVec n :=
  siegelSeries π μ ψ T ω (center n σ)

/-- The operator and scalar use the centered variable and the two
series use the full exponent. The equation holds near every σ. -/
theorem uncentered_functional_equation
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (hn : 0 < n) :
    ∃ M : ℂ → Square n,
      (∀ i j, MeromorphicOn (fun s => M s i j) Set.univ) ∧
      (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → M s = intertwiningMatrix π μ ω s) ∧
      ∀ (ψ : AddChar F ℂ), ConductorZero π ψ →
      ∀ (T : Matrix (Fin n) (Fin n) O), (T+Tᵀ).det ≠ 0 →
        ∃ γ : ℂ → ℂ, MeromorphicOn γ Set.univ ∧
          (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ h, PolarBound π h T →
            γ s = gammaIntegral π (h+1) μ ψ T (centered π ω n s)) ∧
          ∀ σ : ℂ, ∀ᶠ z in 𝓝[≠] σ, ∀ c : CVec n,
            ∑ i, (M (center n z) *ᵥ c) i * uncenteredSeries π μ ψ T ω (n+1-z) i =
              γ (center n z) * ∑ j, c j * uncenteredSeries π μ ψ T ω z j := by
  obtain ⟨M,hm,hi,_,he⟩ := siegel_germ_equation hl hv hp ht hω hsq hn
  refine ⟨M,hm,hi,fun ψ hψ T hT => ?_⟩
  obtain ⟨_,γ,hγ,hg,h⟩ := he ψ hψ T hT
  refine ⟨γ,hγ,hg,fun σ => ?_⟩
  have hc : Tendsto (center n) (𝓝[≠] σ) (𝓝[≠] (center n σ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 σ) (𝓝 σ)) |>.sub_const (((n:ℂ)+1)/2)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro he
    apply hz
    change z - ((n:ℂ)+1)/2 = σ - ((n:ℂ)+1)/2 at he
    exact sub_left_inj.mp he
  filter_upwards [hc.eventually (h (center n σ))] with z hz
  simp only [uncenteredSeries,center_reflect]
  exact hz

end RamifiedSiegelSeries.Local

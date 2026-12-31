module

public import RamifiedSiegelSeries.GunjiThreeLevels

/-! # Characteristic ramified Siegel series with the uncentered parameter -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Filter Gunji
open scoped Topology

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F]
    {μ : Measure (Sym2 (Fin n) → F)}
    {ω : F → ℂ} {β z : ℂ} {ψ : AddChar F ℂ} {T : Matrix (Fin n) (Fin n) O}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ)) (hψ : ConductorZero π ψ)

/-- Apply the unitriangular left eigenbasis of Gunji's quadratic U(p). -/
def characteristicSeries (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (σ : ℂ) : CVec n :=
  B (Nat.card (Level π 1)) (gunjiX π σ) (ω (-1)) n *ᵥ uncenteredSeries π μ ψ T ω σ

def completedSeries (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (β σ : ℂ) : CVec n :=
  completed (Nat.card (Level π 1)) (gunjiX π σ) (ω (-1)) β (uncenteredSeries π μ ψ T ω σ)

theorem completedSeries_apply (i : Fin (n+1)) (σ : ℂ) :
    completedSeries π μ ψ T ω β σ i =
      gamma (Nat.card (Level π 1)) (gunjiX π σ) β i.val * characteristicSeries π μ ψ T ω σ i := rfl

include hl hv hp hψ hω in
theorem completedSeries_last (T : Matrix (Fin n) (Fin n) O) (β σ : ℂ) :
    completedSeries π μ ψ T ω β σ (Fin.last n) =
      gamma (Nat.card (Level π 1)) (gunjiX π σ) β n := by
  rw [completedSeries,completed_last,uncenteredSeries,siegelSeries_last hl hv hp hψ hω,mul_one]

theorem tendsto_sub_punctured (s b : ℂ) :
    Tendsto (fun t : ℂ => t-b) (𝓝[≠] s) (𝓝[≠] (s-b)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact fun e => ht (sub_left_inj.mp e)

variable [MeasurableAdd₂ F] [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    [μ.IsAddLeftInvariant]

include hl hv hp hψ hω ht hsq hβ in
theorem completedSeries_reflected (hT : (T+Tᵀ).det ≠ 0) (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s, Reflected (completedSeries π μ ψ T ω β σ)
      (completedSeries π μ ψ T ω β (n+1-σ)) := by
  by_cases hn : 0 < n
  · obtain ⟨_,_,_,hf⟩ := gunji_local_factor hl hv hp ht hω hsq hβ hn hψ hT
    obtain ⟨_,_,_,hg⟩ := siegel_gunji_equation hl hv hp ht hω hsq hβ hn hψ hT
    have htend : Tendsto (center n) (𝓝[≠] s) (𝓝[≠] (center n s)) :=
      tendsto_sub_punctured s _
    filter_upwards [htend.eventually (hf (center n s)),htend.eventually (hg (center n s)),
      ((tendsto_neg_punctured _).comp htend).eventually (hg (-(center n s)))] with t ht' h1 h2
    refine ⟨?_,?_,?_⟩
    · rw [completedSeries_last hl hv hp hω hψ]
      simpa only [gunjiX,Complex.ofReal_natCast,center,sub_add_cancel] using h1.2.1
    · rw [completedSeries_last hl hv hp hω hψ,gunjiX]
      simpa only [Function.comp_apply,Complex.ofReal_natCast,show -(center n t)+((n:ℂ)+1)/2 = (n:ℂ)+1-t by unfold center;ring] using h2.2.1
    simpa only [completedSeries,uncenteredSeries,gunjiX,Complex.ofReal_natCast,center_reflect,
      show -(center n t)+((n:ℂ)+1)/2 = (n:ℂ)+1-t by unfold center;ring,
      show center n t+((n:ℂ)+1)/2 = t by unfold center;ring] using ht'.2
  · have hn' : n = 0 := by omega
    subst n
    have h (t : ℂ) (i : Fin (0+1)) : completedSeries π μ ψ T ω β t i = 1 := by
      rw [show i = Fin.last 0 by omega,completedSeries_last hl hv hp hω hψ]
      simp [gamma]
    exact Eventually.of_forall fun t => by simp [Reflected,h]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.GunjiExplicit
public import RamifiedSiegelSeries.GunjiRegular

/-!
# The Gunji equations for actual ramified Siegel series

The scalar here is the one from the local Jacquet functional equation.
The same scalar works simultaneously for the cusp matrix, the completed
U(p) channels and the q-Krawtchouk channels. All assertions are identities
on punctured neighborhoods, so a diagonalization is never requested at
an eigenvalue collision.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Filter
open scoped Topology

variable {n : ℕ}

private theorem transpose_series {A : Square n} {v w : CVec n} {g : ℂ}
    (h : ∀ c : CVec n, ∑ i, (A *ᵥ c) i * v i = g * ∑ j, c j * w j) :
    Aᵀ *ᵥ v = g • w := by
  funext i
  have hi := h (Pi.single i 1)
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,ite_mul] using hi

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ} {ψ : AddChar F ℂ} {T : Matrix (Fin n) (Fin n) O}

/-- Simultaneous functional equations in all three bases. In the
quadratic case χ = ω(-1), the common normalizer is γₙ(q^σ) and
the reflected parameter is q^(n+1-σ), with σ = s+(n+1)/2. -/
theorem siegel_gunji_equation
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))
    (hn : 0 < n) (hψ : ConductorZero π ψ) (hT : (T+Tᵀ).det ≠ 0) :
    let q : ℝ := Nat.card (Level π 1)
    let χ := ω (-1)
    ∃ γ : ℂ → ℂ, MeromorphicOn γ Set.univ ∧
      (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ h, PolarBound π h T →
        γ s = gammaIntegral π (h+1) μ ψ T (centered π ω n s)) ∧
      ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s,
        let X := (q:ℂ) ^ (t+((n:ℂ)+1)/2)
        let Y := (q:ℂ) ^ (-t+((n:ℂ)+1)/2)
        let S := siegelSeries π μ ψ T ω
        let u := spectralU π t
        γ t ≠ 0 ∧ Gunji.gamma q X β n ≠ 0 ∧
        Gunji.gamma q X β n • (Gunji.reflection q Y X χ β n *ᵥ S (-t)) = γ t • S t ∧
        (∀ i : Fin (n+1), Gunji.gamma q X β n * Gunji.completed q Y χ β (S (-t)) i.rev =
          γ t * Gunji.completed q X χ β (S t) i) ∧
        (∀ j : Fin (n+1), β^n * fullLambdaZero q u n * fullRatio q u n j.val *
          krawtchoukSeries π μ ψ T ω β (-t) j =
            γ t * krawtchoukSeries π μ ψ T ω β t j) ∧
        γ t * γ (-t) = (β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n) := by
  intro q χ
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < q := by unfold q; exact_mod_cast hm
  have hg := Gunji.good_of_real hq
  have he : β^2 = χ / (q:ℂ) := by simpa [q,χ] using hβ
  have hb : β ≠ 0 := by
    have hh := div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero)) hg.1
    intro h
    exact hh (by rw [← he,h]; norm_num)
  obtain ⟨γ,hγ,hint,hgerm⟩ := siegel_scalar_equation hl hv hp ht hω hsq hβ hn hψ hT
  refine ⟨γ,hγ,hint,fun s ↦ ?_⟩
  filter_upwards [hgerm s,gunji_generic hm n s] with t hf hg'
  let X := (q:ℂ) ^ (t+((n:ℂ)+1)/2)
  let Y := (q:ℂ) ^ (-t+((n:ℂ)+1)/2)
  obtain ⟨hmat,hk,hprod,hne,_⟩ := hf
  obtain ⟨hx,hX,hy,hgap,hr,hd⟩ := hg'
  have hreg : Gunji.Regular q X n := fun k _ hl' ↦ hgap k (by omega)
  have hr' : Gunji.Simple q Y n := Gunji.simple_reflect hg.1 hx hy (hreg.simple hg)
  have hc := Gunji.channel_eq hq hb he (spectralU_ne_zero π t) hX hx hy hr hd hgap
  have hm' := transpose_series hmat
  refine ⟨hne,hreg.gamma_ne hb (Fin.last n),?_,Gunji.completed_of_channel hreg hb hr' hc hm',hk,hprod⟩
  rw [Gunji.raw_cusp_of_channel (hreg.simple hg) hr' hc,Matrix.smul_mulVec] at hm'
  exact hm'

end RamifiedSiegelSeries.Local

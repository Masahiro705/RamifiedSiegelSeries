module

public import RamifiedSiegelSeries.SiegelEquation
public import RamifiedSiegelSeries.MatrixLimitUnique
public import RamifiedSiegelSeries.HaarNormalized

/-!
# One meromorphic matrix for all nondegenerate Fourier indices

The matrix is chosen before the additive character and the coefficient.
The scalar is specified independently by a determinant integral. The
equation holds on punctured neighborhoods of *every* point, including
poles. The polynomial version in SiegelEquation also specializes at poles.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix Polynomial Filter
open scoped Topology

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] {ω : F → ℂ}

/-- The functional equation of the ramified Siegel series, as an equality
of meromorphic germs for every linear combination of standard sections. -/
theorem siegel_germ_equation
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (hn : 0 < n) :
    ∃ M : ℂ → Square n,
      (∀ i j, MeromorphicOn (fun s => M s i j) Set.univ) ∧
      (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → M s = intertwiningMatrix π μ ω s) ∧
      (∀ s : ℂ, M s 0 (Fin.last n) = 1) ∧
      ∀ (ψ : AddChar F ℂ), ConductorZero π ψ →
      ∀ (T : Matrix (Fin n) (Fin n) O), (T+Tᵀ).det ≠ 0 →
        (∀ i, AnalyticOnNhd ℂ (fun s => siegelSeries π μ ψ T ω s i) Set.univ) ∧
        ∃ γ : ℂ → ℂ, MeromorphicOn γ Set.univ ∧
          (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ h, PolarBound π h T →
            γ s = gammaIntegral π (h+1) μ ψ T (centered π ω n s)) ∧
          ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s, ∀ c : CVec n,
            ∑ i, (M t *ᵥ c) i * siegelSeries π μ ψ T ω (-t) i =
              γ t * ∑ j, c j * siegelSeries π μ ψ T ω t j := by
  obtain ⟨D,P,hD,hedge,hM,he⟩ := siegel_functional_equation hl hv hp ht hω hsq hn
  obtain ⟨ν,hν,h0,hne⟩ := exists_scalar_measure hp hn hl hv
  let q := Nat.card (Level π 1)
  have hq : 1 < q := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  let M : ℂ → Square n := fun s => Matrix.of fun i j =>
    rationalContinuation q (P i j) D (fun t => intertwiningMatrix π μ ω t i j) s
  have hm (i j) : MeromorphicOn (fun s => M s i j) Set.univ :=
    rationalContinuation_meromorphicOn hq hD (P i j) (fun t => intertwiningMatrix π μ ω t i j)
  have ha (s : ℂ) (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
      M s = intertwiningMatrix π μ ω s :=
    Matrix.ext fun i j => rationalContinuation_agree (P := P i j) (D := D) (q := q) (s := s)
      (f := fun t => intertwiningMatrix π μ ω t i j) (hM s hs i j)
  refine ⟨M,hm,ha,?_,?_⟩
  · intro s
    dsimp only [M, of_apply]
    rw [rationalContinuation,hedge]
    split
    · exact intertwiningMatrix_edge hl hv hp hω s
    · exact div_self (by assumption)
  · intro ψ hψ T hT
    obtain ⟨h,hb⟩ := exists_polarBound hp hT
    obtain ⟨N,γ,hd,hN,hγ,hi,_,hf⟩ := (he ψ hψ T h hb).2
    refine ⟨siegelSeries_entire hl hv hp ht hψ hb hω,γ,hγ,?_,?_⟩
    · intro s hs r hr
      exact (hi s hs).2.trans (localCoefficient_integral hl hv hp ht hψ hω hsq hs ν hr).2
    · intro s
      have hmn (i j) : ∀ᶠ t in 𝓝[≠] s, M t i j = N t i j :=
        meromorphic_eq_of_halfplane n (hm i j) (hN i j)
          (fun t ht => by rw [ha t ht, (hi t ht).1]) s
      have H : ∀ᶠ t in 𝓝[≠] s, ∀ i j, M t i j = N t i j :=
        eventually_all.mpr fun i => eventually_all.mpr (hmn i)
      filter_upwards [hd s,H] with t hdt ht
      rw [show M t = N t from Matrix.ext (ht · ·)]
      exact hf t hdt

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.MatrixLimitMeromorphic

/-!
# Uniqueness of the continuations

Entire continuations are unique as functions. For meromorphic
continuations the natural statement is equality on the punctured
neighborhood of every parameter. It permits arbitrary values at poles.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Filter
open scoped Topology

theorem meromorphic_eq_of_halfplane (n : ℕ) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f Set.univ) (hg : MeromorphicOn g Set.univ)
    (he : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → f s = g s)
    (s : ℂ) : f =ᶠ[𝓝[≠] s] g := by
  let U := {x : ℂ | ∀ᶠ t in 𝓝[≠] x, f t = g t}
  have hcompl : Uᶜ = {x : ℂ | ∀ᶠ t in 𝓝[≠] x, f t ≠ g t} := by
    ext x
    change (¬∀ᶠ t in 𝓝[≠] x, f t = g t) ↔ ∀ᶠ t in 𝓝[≠] x, f t ≠ g t
    constructor
    · intro hx
      have H := ((hf x trivial).sub (hg x trivial)).eventually_eq_zero_or_eventually_ne_zero
      simp only [Pi.sub_apply, ne_eq, sub_eq_zero] at H
      exact H.resolve_left hx
    · intro hn hy
      obtain ⟨t,ht,ht'⟩ := (Filter.Eventually.and hn hy).exists
      exact ht ht'
  have hcl : IsClosed U := by
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_setOfPred_eventually_nhdsWithin
  have hU : IsClopen U := ⟨hcl,isOpen_setOfPred_eventually_nhdsWithin⟩
  let x := (n : ℝ)*(n+1)/2
  have hs : ∀ᶠ t : ℂ in 𝓝 (x:ℂ), x < t.re + ((n : ℝ)+1)/2 := by
    apply (Complex.continuous_re.continuousAt.add_const (((n : ℝ)+1)/2)).eventually
      (lt_mem_nhds ?_)
    simp only [Complex.ofReal_re, lt_add_iff_pos_right]
    positivity
  have hu : (x:ℂ) ∈ U := (hs.mono he).filter_mono nhdsWithin_le_nhds
  change s ∈ U
  rw [hU.eq_univ ⟨_,hu⟩]
  trivial

variable {n h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] [Finite (Level π 1)]
    [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ψ : AddChar F ℂ} {ω : F → ℂ} {T : Matrix (Fin n) (Fin n) O}

theorem siegelSeries_entire [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h T) (hω : TameQuadratic π ω) (t : Fin (n+1)) :
    AnalyticOnNhd ℂ (fun s => siegelSeries π μ ψ T ω s t) Set.univ :=
  stableSeries_entire hl hv hp ht hψ hb (inverseNorm_spec F hp) hω
    (f := fun s => sectionAt π ω s t) (fun s => sectionAt_standard hp hω s t)

theorem siegelSeries_continuation_unique [MeasurableAdd₂ F] [MeasurableMul₂ F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h T) (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (t : Fin (n+1)) {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hgi : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      G s = ramifiedSeries μ ψ T (sectionAt π ω s t)) :
    G = fun s => siegelSeries π μ ψ T ω s t :=
  stableSeries_continuation_unique hl hv hp ht hψ hb (inverseNorm_spec F hp) hω hsq
    (f := fun s => sectionAt π ω s t) (fun s => sectionAt_standard hp hω s t) hG hgi

end RamifiedSiegelSeries.Local

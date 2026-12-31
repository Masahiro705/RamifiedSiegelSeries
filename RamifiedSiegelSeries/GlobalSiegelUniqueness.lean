module

public import RamifiedSiegelSeries.GlobalSiegelHeckeMatrix
public import RamifiedSiegelSeries.GlobalSiegelCocycle

/-! # The Fricke involution and uniqueness of the classical reflection matrix -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Local Filter Topology
variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}
open QuadraticTwo

variable (s : ℂ)

theorem quadratic_fricke (z : SiegelPoint 2) (C : Coordinates p ω) (i : Fin 3) :
    ∀ᶠ t in 𝓝[≠] s, onDomain (fun g => C.E i.rev g t) (-((p:ℂ) • z.Z)⁻¹) =
      PrimeTwo.X p t * ((PrimeTwo.X p t)⁻¹ ^ i.val * C.E i z.lift t) := by
  obtain ⟨k,hk,he⟩ := z.act_lift (frickePair p 2).real
  filter_upwards [C.continued_fricke i z.lift s,
    C.continued_right i.rev (realFricke p z.lift) s k hk] with t ht hr
  rw [← act_fricke,onDomain_Z,he]
  exact hr.trans ht

theorem trivial_fricke (z : SiegelPoint 2) (h2 : p ≠ 2) (i : Fin 3) :
    ∀ᶠ t in 𝓝[≠] s, onDomain (fun g => PrimeTwo.continued p i.rev g t) (-((p:ℂ) • z.Z)⁻¹) =
      PrimeTwo.X p t * ((PrimeTwo.X p t)⁻¹ ^ i.val * PrimeTwo.continued p i z.lift t) := by
  obtain ⟨k,hk,he⟩ := z.act_lift (frickePair p 2).real
  filter_upwards [PrimeTwo.continued_fricke p h2 i z.lift s,
    PrimeTwo.continued_right p h2 i.rev (realFricke p z.lift) s k hk] with t ht hr
  rw [← act_fricke,onDomain_Z,he]
  exact hr.trans ht

/-- Reflecting the completed functions for all classical Z determines the
matrix as a germ. The competitor need not have meromorphic entries. -/
theorem reflection_unique (V : Fin 3 → Sp 2 ℝ → ℂ → ℂ)
    (hm : ∀ i g, Meromorphic (V i g))
    (hi : ∀ i g {t : ℂ}, t ∈ domain₂ → V i g t = levelSeries p ω i g t)
    (hω : PrimeCharacter p ω) (he : ω (-1) = 1)
    (F : ℂ → ℂ) (hF : ∀ᶠ t in 𝓝[≠] s, F t ≠ 0)
    (A B : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ z : SiegelPoint 2, ∀ᶠ t in 𝓝[≠] s, (fun i => F (3/2-t) * V i z.lift (3/2-t)) =
      A t *ᵥ (fun i => F t * V i z.lift t))
    (hB : ∀ z : SiegelPoint 2, ∀ᶠ t in 𝓝[≠] s, (fun i => F (3/2-t) * V i z.lift (3/2-t)) =
      B t *ᵥ (fun i => F t * V i z.lift t)) :
    A =ᶠ[𝓝[≠] s] B := by
  apply CuspLimit.matrix_unique V hm hi hω he s
  intro g
  obtain ⟨k,hk,hg⟩ := project_factor g
  have hh (i : Fin 3) : V i (project g).lift =ᶠ[𝓝[≠] s] V i g := by
    refine degree_two_unique (hm i _) (hm i _) ?_ s
    intro t ht
    rw [hi _ _ ht,hi _ _ ht,hg,levelSeries_cusp hω,levelSeries_cusp hω,cusp_right _ _ _ hk]
  filter_upwards [hF,hA (project g),hB (project g),eventually_all.mpr hh] with t hn ha hb hc
  have h : A t *ᵥ F t • (fun i => V i (project g).lift t) =
      B t *ᵥ F t • (fun i => V i (project g).lift t) := ha.symm.trans hb
  simp only [hc,Matrix.mulVec_smul] at h
  exact funext fun i => mul_left_cancel₀ hn (congrFun h i)

theorem quadratic_unique (C : Coordinates p ω) (A : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ z : SiegelPoint 2, ∀ᶠ t in 𝓝[≠] s, C.vector z.lift (standard p) (3/2-t) =
      A t *ᵥ C.vector z.lift (standard p) t) :
    A =ᶠ[𝓝[≠] s] fun t =>
      Gunji.reflection p (PrimeTwo.X p t) (PrimeTwo.X p (3/2-t)) 1 (epsilon p) 2 := by
  refine reflection_unique s C.E C.E_meromorphic C.E_eq (.inl C.tame) C.parity
    (standard p) ?_ _ _ h (fun z => C.cusp_germ z.lift s)
  have hne : ∀ᶠ t in 𝓝[≠] s, t ≠ 1/2 := by
    by_cases ht : s = 1/2
    · subst s; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds ht).filter_mono nhdsWithin_le_nhds
  filter_upwards [C.ordinary_germ s,hne] with t ht hn
  have hx := ht.1
  rw [normal_standard p hn] at hx
  exact right_ne_zero_of_mul hx

theorem trivial_unique (h2 : p ≠ 2) (A : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ z : SiegelPoint 2, ∀ᶠ t in 𝓝[≠] s, PrimeTwo.completedVector p z.lift (3/2-t) =
      A t *ᵥ PrimeTwo.completedVector p z.lift t) :
    A =ᶠ[𝓝[≠] s] fun t =>
      Gunji.Trivial.reflection p (PrimeTwo.X p t) (PrimeTwo.X p (3/2-t)) 2 := by
  refine reflection_unique s (PrimeTwo.continued p) (PrimeTwo.continued_meromorphic p)
    (fun i g => PrimeTwo.continued_eq p h2 i g) (.trivial p) rfl Flag.standardFactor ?_ _ _ h ?_
  · have hd := Flag.siegelFactor_diff
    have hn : ∀ᶠ t in 𝓝[≠] s, Flag.siegelFactor t ≠ 0 := by
      refine (hd.analyticAt s).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
      exact Flag.siegelFactor_ne (s := 2) (by norm_num)
        (congrFun (Flag.entire_unique hd (differentiable_const _) he) 2)
    have ha (a : ℂ) : ∀ᶠ t in 𝓝[≠] s, t ≠ a := by
      by_cases ht : s = a
      · subst s; exact self_mem_nhdsWithin
      exact (eventually_ne_nhds ht).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn,ha 0,ha (1/2)] with t ht h₀ h₁
    rw [Flag.siegelFactor_standard h₀ h₁] at ht
    exact right_ne_zero_of_mul ht
  intro z
  filter_upwards [PrimeTwo.continued_germ p z.lift s,PrimeTwo.generic_germ p s] with t ht hg
  rw [PrimeTwo.reflection_eq_gunji p hg] at ht
  exact ht

end RamifiedSiegelSeries.Spherical.SiegelPoint

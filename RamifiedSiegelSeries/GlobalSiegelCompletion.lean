module

public import RamifiedSiegelSeries.GlobalSiegelTwo
public import Mathlib.Analysis.Meromorphic.Order

/-! # Uniqueness, automorphy, and the standard completed function in degree two -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Complex Filter Topology RamifiedSiegelSeries.Spherical.Flag

/-- At removable singularities, meromorphic continuation is unique as a germ.
No constraint on an arbitrarily assigned value at a pole is needed. -/
theorem degree_two_unique {f h : ℂ → ℂ} (hf : Meromorphic f) (hh : Meromorphic h)
    (he : ∀ s ∈ domain₂, f s = h s) (s : ℂ) : f =ᶠ[𝓝[≠] s] h := by
  have hz : meromorphicOrderAt (f-h) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hu : IsOpen domain₂ := isOpen_lt continuous_const continuous_re
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hu.mem_nhds (x := (2:ℂ)) (by norm_num [domain₂]))] with t ht
    exact sub_eq_zero.mpr (he t ht)
  have h' := (hf.sub hh).meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ _) (Set.mem_univ s) hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp h'] with t ht
  exact sub_eq_zero.mp ht

variable (g : Sp 2 ℝ)

theorem continued₂_hasSum {s : ℂ} (hs : s ∈ domain₂) :
    HasSum (fun c : Coset 2 => (volSq c.out g : ℂ)^(-s)) (continued₂ g s) := by
  let e := signedCosetEquiv (by decide : 0 < 2)
  let f := fun c : Coset 2 => e (c,false)
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst (e.injective he)
  have ht := ((degree_two_absolute (metric_pos g) hs).comp_injective hi).mul_left
    ((Nat.factorial 2:ℂ)^s)
  rw [continued₂_cosets g hs]
  exact (ht.congr (fun c => metric_term g c.out s)).hasSum

theorem continued₂_unique {E : ℂ → ℂ} (hm : Meromorphic E)
    (h : ∀ s ∈ domain₂, E s = ∑' c : Coset 2, (volSq c.out g : ℂ)^(-s))
    (s : ℂ) : E =ᶠ[𝓝[≠] s] continued₂ g :=
  degree_two_unique hm (continued₂_meromorphic g)
    (fun t ht => (h t ht).trans (continued₂_cosets g ht).symm) s

theorem numerator_congr {g' : Sp 2 ℝ} (h : ∀ s ∈ domain₂, series g' s = series g s) :
    numerator g' = numerator g := by
  refine entire_unique (numerator_diff g') (numerator_diff g) (z := 2) ?_
  have hu : IsOpen domain₂ := isOpen_lt continuous_const continuous_re
  filter_upwards [hu.mem_nhds (x := (2:ℂ)) (by norm_num [domain₂])] with t ht
  rw [numerator_eq _ ht,numerator_eq _ ht,h t ht]

theorem continued₂_left (γ : Sp 2 ℤ) (s : ℂ) :
    continued₂ (realSp γ * g) s = continued₂ g s := by
  have he := numerator_congr g (g' := realSp γ * g) (fun t _ => series_left g γ t)
  rw [continued₂,continued₂,he]

theorem continued₂_right (k : Sp 2 ℝ) (hk : k.val*Matrix.transpose k.val = 1) (s : ℂ) :
    continued₂ (g*k) s = continued₂ g s := by
  have he := numerator_congr g (g' := g*k) (fun t _ => series_right g k hk t)
  rw [continued₂,continued₂,he]

/-- Standard completion, using the same symmetric denominator on the two
sides even at exceptional point values. -/
def completed₂ (s : ℂ) := numerator g s / extraFactor s

theorem completed₂_meromorphic : Meromorphic (completed₂ g) :=
  fun s => ((numerator_diff g).analyticAt s).meromorphicAt.div
    (extraFactor_diff.analyticAt s).meromorphicAt

theorem completed₂_reflection (s : ℂ) : completed₂ g (3/2-s) = completed₂ g s := by
  rw [completed₂,completed₂,numerator_reflect,extraFactor_reflect]

theorem completed₂_eq {s : ℂ} (hs : s ∈ domain₂) :
    completed₂ g s = standardFactor s * series g s := by
  have h : 3/2 < s.re := hs
  have hs₀ : s ≠ 0 := ne_zero_of_one_lt_re (by linarith)
  have hs₁ : s ≠ 1/2 := by intro e; rw [e] at h; norm_num at h
  have he := siegelFactor_ne h
  rw [siegelFactor_standard hs₀ hs₁] at he
  rw [completed₂,numerator_eq g hs,siegelFactor_standard hs₀ hs₁,mul_assoc,
    mul_div_cancel_left₀ _ (left_ne_zero_of_mul he)]

theorem completed₂_germ (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, completed₂ g t = standardFactor t * continued₂ g t := by
  apply degree_two_unique (completed₂_meromorphic g)
    (standardFactor_meromorphic.mul (continued₂_meromorphic g)) _ s
  intro t ht
  rw [Pi.mul_apply,completed₂_eq g ht,continued₂_eq g ht]

theorem completed₂_cosets {s : ℂ} (hs : s ∈ domain₂) :
    completed₂ g s = completedRiemannZeta (2*s) * completedRiemannZeta (4*s-2) *
      ∑' c : Coset 2, (volSq c.out g : ℂ)^(-s) := by
  rw [completed₂_eq _ hs,series_eq_cosets_two _ hs,standardFactor]

/-- Absolute convergence, meromorphic continuation of the standard
completion, and reflection with no excluded spectral parameter. -/
theorem completed₂_functional_equation :
    ∃ E : ℂ → ℂ, Meromorphic E ∧
      (∀ s ∈ domain₂, HasSum (fun c : Coset 2 =>
        completedRiemannZeta (2*s) * completedRiemannZeta (4*s-2) *
          (volSq c.out g : ℂ)^(-s)) (E s)) ∧ ∀ s, E (3/2-s) = E s := by
  refine ⟨completed₂ g,completed₂_meromorphic g,?_,completed₂_reflection g⟩
  intro s hs
  rw [completed₂_eq g hs,← continued₂_eq g hs]
  exact (continued₂_hasSum g hs).mul_left _

end RamifiedSiegelSeries.Spherical

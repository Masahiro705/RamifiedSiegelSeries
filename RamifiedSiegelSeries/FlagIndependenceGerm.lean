module

public import RamifiedSiegelSeries.FlagIndependenceMatrix

/-!
# Linear independence and uniqueness after meromorphic continuation

The quantifiers over group elements and punctured neighborhoods need
not commute. Three fixed test points suffice to establish uniqueness
of the coefficients, including the entries of a reflection matrix.
No regularity of the candidate coefficients is needed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.CuspLimit
open Matrix Finset Filter Topology

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}
    (V : Fin (2+1) → Sp 2 ℝ → ℂ → ℂ)
    (hm : ∀ i g, Meromorphic (V i g))
    (hinit : ∀ i g {s : ℂ}, s ∈ domain₂ → V i g s = levelSeries p ω i g s)
    (hω : PrimeCharacter p ω) (he : ω (-1) = 1)

private theorem cancel_sample {t : ℕ} {z : ℂ} (ht : (sample V t z).det ≠ 0)
    (a b : Fin 3 → ℂ)
    (h : ∀ j : Fin 3, ∑ i, a i * V i (cuspRay j t) z = ∑ i, b i * V i (cuspRay j t) z) :
    a = b := by
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
  funext j
  simp only [mulVec,dotProduct,sample,of_apply,mul_comm _ (a _),mul_comm _ (b _)]
  exact h j

variable (s : ℂ)
include hm hinit hω he

theorem independent_germ :
    ∀ᶠ t in 𝓝[≠] s, LinearIndependent ℂ (fun i : Fin (2+1) => fun g => V i g t) := by
  obtain ⟨k,hk⟩ := sample_germ V hm hinit hω he
  filter_upwards [hk s] with t ht
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hz : a = 0 := by
    refine cancel_sample V ht a 0 (fun j => ?_)
    have h := congrFun ha (cuspRay j k)
    rw [Finset.sum_apply] at h
    simpa using h
  exact fun i => congrFun hz i

theorem coefficient_unique (a b : ℂ → Fin 3 → ℂ)
    (h : ∀ g, ∀ᶠ t in 𝓝[≠] s, ∑ i, a t i * V i g t = ∑ i, b t i * V i g t) :
    a =ᶠ[𝓝[≠] s] b := by
  obtain ⟨k,hk⟩ := sample_germ V hm hinit hω he
  filter_upwards [hk s,eventually_all.mpr (fun j => h (cuspRay j k))] with t ht h'
  exact cancel_sample V ht _ _ h'

theorem matrix_unique (A B : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ g, ∀ᶠ t in 𝓝[≠] s, A t *ᵥ (fun i => V i g t) = B t *ᵥ (fun i => V i g t)) :
    A =ᶠ[𝓝[≠] s] B := by
  have he' (j : Fin 3) : ∀ᶠ t in 𝓝[≠] s, A t j = B t j := by
    apply coefficient_unique V hm hinit hω he s (fun t => A t j) (fun t => B t j)
    intro g
    filter_upwards [h g] with t ht
    exact congrFun ht j
  filter_upwards [eventually_all.mpr he'] with t ht
  exact Matrix.ext fun i j => congrFun (ht i) j

theorem reflection_unique (F : ℂ → ℂ) (hF : ∀ᶠ t in 𝓝[≠] s, F t ≠ 0)
    (A B : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ g, ∀ᶠ t in 𝓝[≠] s, (fun i => F (3/2-t) * V i g (3/2-t)) =
      A t *ᵥ (fun i => F t * V i g t))
    (hB : ∀ g, ∀ᶠ t in 𝓝[≠] s, (fun i => F (3/2-t) * V i g (3/2-t)) =
      B t *ᵥ (fun i => F t * V i g t)) :
    A =ᶠ[𝓝[≠] s] B := by
  refine matrix_unique V hm hinit hω he s A B (fun g => ?_)
  filter_upwards [hF,hA g,hB g] with t ht ha hb
  have h : A t *ᵥ F t • (fun i => V i g t) = B t *ᵥ F t • (fun i => V i g t) :=
    ha.symm.trans hb
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul] at h
  exact funext fun i => mul_left_cancel₀ ht (congrFun h i)

end RamifiedSiegelSeries.Spherical.CuspLimit

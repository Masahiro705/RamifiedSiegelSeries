module

public import RamifiedSiegelSeries.FlagQuadraticContinuation
public import RamifiedSiegelSeries.FlagGunjiMatrix
public import RamifiedSiegelSeries.FlagGunjiAction

/-! # Functional equation in the original and characteristic bases -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

open Matrix Filter Topology PrimeTwo

def epsilon (p : ℕ) := q p (-(1/2))

theorem epsilon_sq (p : ℕ) [Fact p.Prime] : epsilon p ^ 2 = 1/p := by
  rw [epsilon,q_neg,inv_pow,q_half,one_div]

theorem epsilon_ne (p : ℕ) [Fact p.Prime] : epsilon p ≠ 0 := q_ne p _

theorem delta_X (p : ℕ) [Fact p.Prime] (s : ℂ) :
    q p (3/2) * delta p s = X p (3/2-s) - p * X p s := by
  change q p (3/2) * (q p (-(2*s-3/2)) - p * q p (2*s-3/2)) =
    q p (2*(3/2-s)) - p * q p (2*s)
  rw [mul_sub,mul_left_comm _ (p:ℂ),← q_add,← q_add]
  ring_nf

private theorem avoid_zeros {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hn : f 2 ≠ 0) (s : ℂ) : ∀ᶠ t in 𝓝[≠] s, f t ≠ 0 ∧ f (3/2-t) ≠ 0 := by
  have h {u : ℂ → ℂ} (hu : Differentiable ℂ u) {a : ℂ} (ha : u a ≠ 0) :
      ∀ᶠ t in 𝓝[≠] s, u t ≠ 0 := by
    refine (hu.analyticAt s).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz => ?_
    exact ha (congrFun (entire_unique hu (differentiable_const _) hz) a)
  have dd : Differentiable ℂ (fun t : ℂ => 3/2-t) := by fun_prop
  exact (h hd hn).and (h (hd.comp dd) (a := -(1/2)) (by
    simp only [show (3:ℂ)/2 - -(1/2) = 2 by norm_num]; exact hn))

namespace Coordinates
variable (C : Coordinates p ω) (g : Sp 2 ℝ)

def vector (F : ℂ → ℂ) (s : ℂ) (i : Fin (2+1)) := F s * C.continued g i s

theorem scaled (F : ℂ → ℂ) {s : ℂ} (hn : normal p s ≠ 0) (hd : delta p s ≠ 0) :
    let v := C.vector g F s
    v 1 = F s / normal p s * C.mid g s ∧
    v 2 + p * v 0 = F s / normal p s * C.plus g s ∧
    (X p (3/2-s) - p * X p s) * (v 2 - (p:ℂ)^2 * v 0) =
      q p (3/2) * (F s / normal p s * C.minus g s) := by
  obtain ⟨hm,hp,hq⟩ := C.recover_eq g hn hd
  simp only [vector,← hm,← hp,← hq,← delta_X p s,← mul_assoc (F s / normal p s) (normal p s),
    div_mul_cancel₀ _ hn]
  exact ⟨trivial,by ring,by ring⟩

include C in
theorem ordinary_germ (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, normal p t ≠ 0 ∧ normal p (3/2-t) ≠ 0 ∧ delta p t ≠ 0 ∧
      delta p (3/2-t) ≠ 0 := by
  have h : (2:ℂ) ∈ domain₂ := by norm_num [domain₂]
  filter_upwards [avoid_zeros (normal_diff p C.h2) (normal_ne p C.even h) s,
    avoid_zeros (delta_diff p) (delta_ne p h) s] with t hn hd
  exact ⟨hn.1,hn.2,hd⟩

theorem reversal (F : ℂ → ℂ) (s : ℂ)
    (hc : ∀ᶠ t in 𝓝[≠] s, normal p t * F (3/2-t) = normal p (3/2-t) * F t) :
    ∀ᶠ t in 𝓝[≠] s, ∀ i : Fin (2+1),
      Gunji.completed p (X p (3/2-t)) 1 (epsilon p) (C.vector g F (3/2-t)) i =
      Gunji.completed p (X p t) 1 (epsilon p) (C.vector g F t) i.rev := by
  filter_upwards [C.ordinary_germ s, generic_germ p s,hc] with t ht hg he
  obtain ⟨hn,hn',hd,hd'⟩ := ht
  have he' : F (3/2-t) / normal p (3/2-t) = F t / normal p t := by
    rw [div_eq_div_iff hn' hn,mul_comm,mul_comm (F t),he]
  obtain ⟨a,b,c⟩ := C.scaled g F hn hd
  obtain ⟨a',b',c'⟩ := C.scaled g F hn' hd'
  rw [he',C.mid_reflect] at a'
  rw [he',plus,C.residue_reflect] at b'
  rw [he',minus,C.residue_reflect,sub_sub_cancel] at c'
  exact gunji_reversal (PrimeTwo.good p) (X_ne p t) (X_reflection p t) hg.1
    (epsilon_sq p) _ _ (a'.trans a.symm) (b'.trans b.symm) (c'.trans c.symm)

theorem reflection (F : ℂ → ℂ) (s : ℂ)
    (hc : ∀ᶠ t in 𝓝[≠] s, normal p t * F (3/2-t) = normal p (3/2-t) * F t) :
    ∀ᶠ t in 𝓝[≠] s, C.vector g F (3/2-t) =
      Gunji.reflection p (X p t) (X p (3/2-t)) 1 (epsilon p) 2 *ᵥ C.vector g F t := by
  filter_upwards [C.reversal g F s hc,generic_germ p s] with t ht hg
  exact (Gunji.completed_iff 1 (PrimeTwo.good p) (X_ne p t) (X_reflection p t)
    hg.1 (epsilon_ne p) _ _).mp ht

theorem normal_reflection (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, C.vector g (normal p) (3/2-t) =
      Gunji.reflection p (X p t) (X p (3/2-t)) 1 (epsilon p) 2 *ᵥ C.vector g (normal p) t :=
  C.reflection g (normal p) s (Eventually.of_forall fun _ => mul_comm _ _)

end Coordinates

end RamifiedSiegelSeries.Spherical.QuadraticTwo

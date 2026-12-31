module

public import RamifiedSiegelSeries.GlobalDigits

/-!
# Simultaneous global U(p) action and functional equation in degree one

Both eigenfunctions are defined by combinations of the oldforms at z
and pz. The eigenidentity comes from the integral representatives on a
half-plane and is extended as an identity of entire functions.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex Set Filter
open scoped UpperHalfPlane Topology
variable (p : ℕ) [Fact p.Prime] (z : ℍ)

/-- Weight-zero normalization, one over the degree of the correspondence. -/
def up (f : ℍ → ℂ) (z : ℍ) : ℂ := (∑ b : ZMod p, f (digit p z b)) / p

def partner (s : ℂ) := entire z s - (p:ℂ)^(s-1)*entire (dilate p z) s

theorem exchange (s : ℂ) : stabilized p z (1-s) = partner p z s := by
  rw [stabilized,partner,entire_reflect,entire_reflect,neg_sub]

private theorem an {f : ℂ → ℂ} (h : Differentiable ℂ f) : AnalyticOnNhd ℂ f univ :=
  fun z _ => h.analyticAt z

theorem up_stabilized (s : ℂ) :
    up p (fun w => stabilized p w s) z = (p:ℂ)^(s-1)*stabilized p z s := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have h₁ : Differentiable ℂ (fun t : ℂ => ∑ b : ZMod p, stabilized p (digit p z b) t) :=
    Differentiable.fun_sum fun _ _ => stabilized_diff _ _
  have h₂ : Differentiable ℂ (fun t : ℂ => (p:ℂ)^t * stabilized p z t) :=
    (differentiable_id.const_cpow (.inl hp)).mul (stabilized_diff p z)
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] 2, 1 < t.re :=
    ((continuous_re.continuousAt (x := (2:ℂ))).continuousWithinAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re)))
  have hh := (an h₁).eq_of_frequently_eq (an h₂)
    (ht.mono (fun t h => digit_sum (p := p) z h)).frequently
  rw [up,congrFun hh s,cpow_sub _ _ hp,cpow_one]
  ring

theorem up_partner (s : ℂ) :
    up p (fun w => partner p w s) z = (p:ℂ)^(-s)*partner p z s := by
  simpa only [exchange,show 1-s-1 = -s by ring] using up_stabilized p z (1-s)

/-- The level-one Hecke relation on the oldform.
The identity holds also at coincident eigenvalues. -/
theorem oldform_relation (s : ℂ) :
    up p (fun w => entire w s) z + (p:ℂ)⁻¹ * entire (dilate p z) s =
      ((p:ℂ)^(s-1) + (p:ℂ)^(-s)) * entire z s := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  let W := fun t : ℂ => (p:ℂ)^(t-1) - (p:ℂ)^(-t)
  have hW : Differentiable ℂ W := ((differentiable_id.sub_const 1).const_cpow (.inl hp)).sub
    (differentiable_id.neg.const_cpow (.inl hp))
  let E := fun t : ℂ => up p (fun w => entire w t) z + (p:ℂ)⁻¹ * entire (dilate p z) t -
    ((p:ℂ)^(t-1) + (p:ℂ)^(-t)) * entire z t
  have hE : Differentiable ℂ E := by
    have hu : Differentiable ℂ (fun t : ℂ => up p (fun w => entire w t) z) :=
      (Differentiable.fun_sum (fun _ _ => entire_diff _)).div_const _
    exact (hu.add ((entire_diff _).const_mul _)).sub
      ((((differentiable_id.sub_const 1).const_cpow (.inl hp)).add
        (differentiable_id.neg.const_cpow (.inl hp))).mul (entire_diff _))
  have hn : W 1 ≠ 0 := by
    have h : (p:ℂ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
    rw [show W 1 = 1 - (p:ℂ)⁻¹ by simp [W,cpow_neg]]
    exact sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp h))
  have hh : ∀ᶠ t : ℂ in 𝓝[≠] 1, E t = 0 := by
    filter_upwards [(hW.continuous.continuousWithinAt (s := ({1} : Set ℂ)ᶜ)).eventually
      (eventually_ne_nhds hn)] with t ht
    have h := up_stabilized p z t
    have h' := up_partner p z t
    have ha : (p:ℂ)^(t-1)*(p:ℂ)^(-t) = (p:ℂ)⁻¹ := by
      rw [← cpow_add _ _ hp,show t-1 + -t = -1 by ring,cpow_neg,cpow_one]
    simp only [up,stabilized,partner,Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,
      mul_div_assoc] at h h'
    apply mul_left_cancel₀ ht
    unfold E W up
    rw [← ha]
    linear_combination (p:ℂ)^(t-1) * h - (p:ℂ)^(-t) * h'
  exact sub_eq_zero.mp (congrFun ((an hE).eq_of_frequently_eq
    (an (differentiable_const (0:ℂ))) hh.frequently) s)

end RamifiedSiegelSeries.Elliptic

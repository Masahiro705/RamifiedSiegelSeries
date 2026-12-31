module

public import RamifiedSiegelSeries.GlobalTwistAction
public import RamifiedSiegelSeries.GlobalRamified

/-! # Automorphy and the two Hecke eigenvalues after continuation -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex UpperHalfPlane CongruenceSubgroup Filter Set
open scoped MatrixGroups Topology

theorem continue_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] 2, 1 < t.re :=
    ((continuous_re.continuousAt (x := (2:ℂ))).continuousWithinAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re)))
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  exact ha.eq_of_frequently_eq (fun z _ => hg.analyticAt z) (ht.mono he).frequently

namespace FourierTwist
variable {p : ℕ} [Fact p.Prime] {χ : ZMod p → ℂ} {G : ℂ}
    (z : ℍ) (h : FourierTwist p χ G)

include h

theorem cuspA_eq {s : ℂ} (hs : 1 < s.re) :
    cuspA p χ z s = twistedSum z (leftTwist p χ) s := (h.cuspA_sum z hs).tsum_eq.symm

theorem cuspB_eq {s : ℂ} (hs : 1 < s.re) :
    cuspB p χ z s = twistedSum (dilate p z) (rightTwist p χ) s := (h.cuspB_sum z hs).tsum_eq.symm

theorem up_A (s : ℂ) :
    up p (fun w => cuspA p χ w s) z = (p:ℂ)^(s-1) * cuspA p χ z s := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hf : Differentiable ℂ (fun t => up p (fun w => cuspA p χ w t) z) :=
    (Differentiable.fun_sum (fun _ _ => h.cuspA_diff _)).div_const _
  have hg : Differentiable ℂ (fun t : ℂ => (p:ℂ)^(t-1) * cuspA p χ z t) :=
    ((differentiable_id.sub_const _).const_cpow (.inl hp)).mul (h.cuspA_diff z)
  refine congrFun (continue_eq hf hg ?_) s
  intro t ht
  simp only [h.cuspA_eq _ ht]
  exact up_leftTwist p χ z h.bound h.zero ht

theorem up_B (s : ℂ) :
    up p (fun w => cuspB p χ w s) z = (p:ℂ)^(-s) * cuspB p χ z s := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hf : Differentiable ℂ (fun t => up p (fun w => cuspB p χ w t) z) :=
    (Differentiable.fun_sum (fun _ _ => h.cuspB_diff _)).div_const _
  have hg : Differentiable ℂ (fun t : ℂ => (p:ℂ)^(-t) * cuspB p χ z t) :=
    (differentiable_id.neg.const_cpow (.inl hp)).mul (h.cuspB_diff z)
  refine congrFun (continue_eq hf hg ?_) s
  intro t ht
  have hz : ∑ x, χ x = 0 := by simpa [phase,h.zero] using h.gauss 0
  simp only [h.cuspB_eq _ ht]
  exact up_rightTwist p χ z h.bound hz ht

variable (hm : ∀ x y, χ (x*y) = χ x * χ y) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 p)
include hm hγ

theorem cuspA_smul (s : ℂ) :
    cuspA p χ (γ • z) s = χ (γ 1 1) * cuspA p χ z s := by
  refine congrFun (continue_eq (h.cuspA_diff _) ((h.cuspA_diff _).const_mul _) ?_) s
  intro t ht
  simp only [h.cuspA_eq _ ht]
  exact leftTwist_smul p χ z hm hγ t

theorem cuspB_smul (s : ℂ) :
    cuspB p χ (γ • z) s = χ (γ 0 0) * cuspB p χ z s := by
  refine congrFun (continue_eq (h.cuspB_diff _) ((h.cuspB_diff _).const_mul _) ?_) s
  intro t ht
  simp only [h.cuspB_eq _ ht]
  exact rightTwist_smul p χ z hm hγ t

end FourierTwist
end RamifiedSiegelSeries.Elliptic

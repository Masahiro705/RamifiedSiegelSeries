module

public import RamifiedSiegelSeries.GlobalPrimeEigen
public import RamifiedSiegelSeries.GlobalPrimeAutomorphy

/-!
# Gunji's completed reversal for the three trivial-character eigensections

The comparison with the Hecke-orbit continuation takes place away
from spectral collisions. The excluded parameters are locally discrete,
so the reversal is an identity of meromorphic germs at every point.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Matrix Filter Gunji
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

theorem good : Good (p:ℂ) := by
  refine ⟨p_ne p,fun k hk => ?_⟩
  exact_mod_cast (one_lt_pow₀ (Fact.out : p.Prime).one_lt hk.ne').ne'

theorem generic_initial {s : ℂ} (hs : s ∈ domain₂) : Trivial.Generic p (X p s) 2 := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : (p:ℝ)^3 < ‖X p s‖ := by
    change 3/2 < s.re at hs
    rw [X,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      ← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt hp
    norm_num
    linarith
  constructor
  · intro i _ hi he
    have h : (p:ℝ)^i < ‖X p s‖^2 := by
      refine (pow_le_pow_right₀ hp.le (show i ≤ 3*2 by omega)).trans_lt ?_
      rw [pow_mul]
      exact pow_lt_pow_left₀ hn (by positivity) (by decide)
    have he' := congrArg norm he
    rw [norm_pow,norm_pow,Complex.norm_natCast] at he'
    exact h.ne he'.symm
  intro i hi he
  rw [he,norm_pow,Complex.norm_natCast] at hn
  exact (not_lt.mpr (pow_le_pow_right₀ hp.le hi)) hn

private theorem avoid {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} (ha : f 2 ≠ a) (s : ℂ) : ∀ᶠ t in 𝓝[≠] s, f t ≠ a := by
  have hu : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => a) Set.univ := fun _ _ => analyticAt_const
  exact ((hu s trivial).eventually_eq_or_eventually_ne (hc s trivial)).resolve_left
    (fun he => ha (congrFun (hu.eq_of_eventuallyEq hc he) 2))

theorem generic_germ (s : ℂ) : ∀ᶠ t in 𝓝[≠] s, Trivial.Generic p (X p t) 2 := by
  have h := generic_initial p (s := 2) (by norm_num [domain₂])
  have h₁ : ∀ᶠ t in 𝓝[≠] s, ∀ k : Fin 3, X p t ^ 2 ≠ (p:ℂ)^(k.val+2) :=
    eventually_all.mpr fun k => avoid (Differentiable.fun_pow (X_diff p) 2)
      (h.1 (k.val+2) (by omega) (by omega)) s
  have h₂ : ∀ᶠ t in 𝓝[≠] s, ∀ k : Fin 4, X p t ≠ (p:ℂ)^k.val :=
    eventually_all.mpr fun k => avoid (X_diff p) (h.2 k.val (by omega)) s
  filter_upwards [h₁,h₂] with t ht ht'
  refine ⟨?_,fun i hi => ht' ⟨i,by omega⟩⟩
  intro i hl hr
  simpa [Nat.sub_add_cancel hl] using ht ⟨i-2,by omega⟩

theorem det_A_generic {s : ℂ} (h : Trivial.Generic p (X p s) 2) : (A p s).det ≠ 0 := by
  have h₀ := h.2 0 (by decide)
  rw [pow_zero] at h₀
  rw [det_A]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h₀))
    (sub_ne_zero.mpr (h.1 2 (by decide) (by decide))))
    (mul_ne_zero (pow_ne_zero _ (p_ne p)) (pow_ne_zero _ (X_ne p s)))

theorem reflection_eq_gunji {s : ℂ} (h : Trivial.Generic p (X p s) 2) :
    reflection p s = Trivial.reflection p (X p s) (X p (3/2-s)) 2 := by
  have hx := X_ne p s
  have hy := X_reflection p s
  have ht := det_A_generic p (h.reflect (p_ne p) hx hy)
  have he : A p (3/2-s) * Trivial.reflection p (X p s) (X p (3/2-s)) 2 = A p s :=
    orbitMatrix_reflection (good p) hx hy h
  rw [reflection,← he,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),
    Matrix.one_mul]

def characteristic (i : Fin (2+1)) (g : Sp 2 ℝ) (s : ℂ) :=
  Trivial.completed p (X p s) (completedVector p g s) i

theorem characteristic_germ (g : Sp 2 ℝ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, ∀ i : Fin (2+1),
      characteristic p i g (3/2-t) = characteristic p i.rev g t := by
  filter_upwards [generic_germ p s,continued_germ p g s] with t ht he
  rw [reflection_eq_gunji p ht] at he
  exact (Trivial.completed_iff (good p) (X_ne p t) (X_reflection p t) ht _ _).mpr he

theorem characteristic_eq (h2 : p ≠ 2) (i : Fin (2+1)) (g : Sp 2 ℝ)
    {s : ℂ} (hs : s ∈ domain₂) :
    characteristic p i g s = Trivial.gamma p (X p s) i.val *
      (Flag.standardFactor s * ∑ j, Trivial.B p (X p s) 2 i j * levelSeries p 1 j g s) := by
  simp only [characteristic,Trivial.completed,Matrix.mulVec,dotProduct,completedVector,
    continued_eq p h2 _ _ hs,Finset.mul_sum,mul_left_comm (Flag.standardFactor s)]


theorem gamma_meromorphic (i : ℕ) : Meromorphic (fun s => Trivial.gamma p (X p s) i) := by
  have h := X_meromorphic p
  unfold Trivial.gamma gamma
  fun_prop

theorem B_meromorphic (i j : Fin (2+1)) :
    Meromorphic (fun s => Trivial.B p (X p s) 2 i j) := by
  have h := X_meromorphic p
  have hb (r : ℕ) : Meromorphic (fun s => b p (X p s) (p:ℂ)⁻¹ i.val r) := by
    unfold b
    split
    · unfold d
      fun_prop
    exact Meromorphic.const _
  simp_rw [Trivial.B_apply]
  fun_prop

theorem characteristic_meromorphic (i : Fin (2+1)) (g : Sp 2 ℝ) :
    Meromorphic (characteristic p i g) := by
  unfold characteristic Trivial.completed Matrix.mulVec dotProduct
  exact (gamma_meromorphic p _).fun_mul (Meromorphic.fun_sum fun j _ =>
    (B_meromorphic p i j).fun_mul (completedVector_meromorphic p j g))

theorem characteristic_reflection (g : Sp 2 ℝ) {s : ℂ}
    (h₀ : s ≠ 0) (h₁ : s ≠ 1/2) (h₂ : s ≠ 1) (h₃ : s ≠ 3/2)
    (h : Flag.siegelFactor s ≠ 0) (h' : Flag.siegelFactor (3/2-s) ≠ 0)
    (hs : Trivial.Generic p (X p s) 2) (i : Fin (2+1)) :
    characteristic p i g (3/2-s) = characteristic p i.rev g s := by
  have he := continued_reflection p g h₀ h₁ h₂ h₃ h h' (det_A_generic p hs)
  rw [reflection_eq_gunji p hs] at he
  exact (Trivial.completed_iff (good p) (X_ne p s) (X_reflection p s) hs _ _).mpr he i


private theorem up_linear (a : Fin (2+1) → ℂ) (c : ℂ)
    (V : Sp 2 ℝ → Fin (2+1) → ℂ) (g : Sp 2 ℝ) :
    classicalUp p (fun x => c * ∑ j, a j * V x j) g =
      c * ∑ j, a j * classicalUp p (fun x => V x j) g := by
  unfold classicalUp
  rw [← Finset.mul_sum,mul_div_assoc,Finset.sum_comm,Finset.sum_div]
  simp_rw [← Finset.mul_sum,mul_div_assoc]

private theorem characteristic_as_sum (i : Fin (2+1)) (g : Sp 2 ℝ) (s : ℂ) :
    characteristic p i g s = (Trivial.gamma p (X p s) i.val * Flag.standardFactor s) *
      ∑ j, Trivial.B p (X p s) 2 i j * continued p j g s := by
  simp only [characteristic,Trivial.completed,mulVec,dotProduct,completedVector,
    Finset.mul_sum,mul_assoc,mul_left_comm (Flag.standardFactor s)]

theorem characteristic_up (h2 : p ≠ 2) (i : Fin (2+1)) (g : Sp 2 ℝ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, X p t * classicalUp p (fun x => characteristic p i x t) g =
      eigen p (X p t) 2 i * characteristic p i g t := by
  filter_upwards [generic_germ p s,eventually_all.mpr
    (fun j => continued_up p h2 j g s)] with t hg h
  let v (x : Sp 2 ℝ) (j : Fin (2+1)) := continued p j x t
  let b := Trivial.B p (X p t) 2
  let m := Trivial.M p (X p t) 2
  let c := Trivial.gamma p (X p t) i.val * Flag.standardFactor t
  have he : X p t • (fun j => classicalUp p (fun x => v x j) g) = m *ᵥ v g :=
    funext h
  have hb : b * m = diagonal (eigen p (X p t) 2) * b :=
    Trivial.B_mul_M (good p) (hg.1.simple (good p))
  simp only [characteristic_as_sum]
  rw [up_linear p (b i) c v g,mul_left_comm (X p t) c,mul_left_comm (eigen _ _ _ _) c]
  congr 1
  change (X p t • (b *ᵥ fun j => classicalUp p (fun x => v x j) g)) i =
    eigen p (X p t) 2 i * (b *ᵥ v g) i
  rw [← Matrix.mulVec_smul,he,mulVec_mulVec,hb,← mulVec_mulVec,Matrix.mulVec_diagonal]

theorem characteristic_sum (h2 : p ≠ 2) (g : Sp 2 ℝ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, ∑ i, characteristic p i g t =
      Flag.standardFactor t * continued₂ g t := by
  filter_upwards [generic_germ p s,continued_sum p h2 g s] with t hg ht
  let v := completedVector p g t
  let b := Trivial.B p (X p t) 2
  let c := Trivial.C p (X p t) 2
  have he : c *ᵥ b *ᵥ v = v := by
    rw [mulVec_mulVec,show c * b = 1 from Trivial.C_mul_B (good p) hg,one_mulVec]
  have hv : ∑ i, v i = Flag.standardFactor t * continued₂ g t := by
    simp only [v,completedVector,← Finset.mul_sum,ht]
  rw [← hv]
  conv_rhs => rw [← he]
  change _ = ∑ i, ∑ j, c i j * (b *ᵥ v) j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,show ∑ i, c i j = _ from sum_C (good p) hg j]
  rfl

end RamifiedSiegelSeries.Spherical.PrimeTwo

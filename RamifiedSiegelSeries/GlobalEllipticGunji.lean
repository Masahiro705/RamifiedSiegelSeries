module

public import RamifiedSiegelSeries.GlobalRamifiedAction
public import RamifiedSiegelSeries.GlobalThetaUp
public import RamifiedSiegelSeries.TrivialReflection

/-!
# Gunji's matrices acting on actual elliptic series

We use the digit average for U(p). In weight zero this leaves the
factor p^(-s) in front of the matrix at X=p^(2s). In holomorphic
weight k the matrix parameter is X=p^k. The trivial-character vector
uses the dilated form and the normalized difference of the oldforms.
The ramified vector orders the two completed cusps as B, A.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex UpperHalfPlane Matrix Finset
open scoped MatrixGroups

variable (p : ℕ) [Fact p.Prime] (z : ℍ)

private theorem pne : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)

private theorem pone : (p:ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)

def oldVector (p : ℕ) (f g : ℍ → ℂ) (z : ℍ) : Fin 2 → ℂ :=
  ![f z, (p:ℂ)/(p-1) * g z]

def upVector (f : ℍ → Fin 2 → ℂ) (z : ℍ) (i : Fin 2) : ℂ :=
  up p (fun w => f w i) z

private theorem up_const_mul (a : ℂ) (f : ℍ → ℂ) :
    up p (fun w => a * f w) z = a * up p f z := by
  rw [up,up,← Finset.mul_sum,mul_div_assoc]

private theorem oldVector_action (f g : ℍ → ℂ) (d X : ℂ)
    (hf : d * up p f z = f z + g z) (hg : d * up p g z = X / p * g z) :
    d • upVector p (oldVector p f g) z =
      Gunji.Trivial.M p X 1 *ᵥ oldVector p f g z := by
  have hp := pne p
  have hq := pone p
  funext i
  fin_cases i
  · change d * up p f z = _
    rw [hf]
    simp [mulVec,dotProduct,Fin.sum_univ_two,oldVector,Gunji.Trivial.entry,
      Gunji.τ,Nat.Ioc_succ_singleton]
    field_simp
  change d * up p (fun w => (p:ℂ)/(p-1)*g w) z = _
  rw [up_const_mul,mul_left_comm,hg]
  simp [mulVec,dotProduct,Fin.sum_univ_two,oldVector,Gunji.Trivial.entry,Gunji.τ]
  ring

variable {k : ℕ}

def holomorphicVector (hk : 3 ≤ k) : ℍ → Fin 2 → ℂ :=
  oldVector p (fun w => ModularForm.E hk (dilate p w))
    (fun w => ModularForm.E hk w - ModularForm.E hk (dilate p w))

theorem up_holomorphicVector (hk : 3 ≤ k) :
    upVector p (holomorphicVector p hk) z =
      Gunji.Trivial.M p ((p:ℂ)^k) 1 *ᵥ holomorphicVector p hk z := by
  have hp := pne p
  rw [← one_smul ℂ (upVector p _ _)]
  apply oldVector_action
  · rw [up_E_dilate,one_mul,add_sub_cancel]
  rw [up_E_stabilized,one_mul,show (p:ℂ)^k / p = (p:ℂ)^(k-1) by
    rw [div_eq_iff hp,← pow_succ,Nat.sub_add_cancel (by omega)]]

def thetaVector (C : TypeII k) : ℍ → Fin 2 → ℂ :=
  oldVector p (fun w => codeTheta C (dilate p w))
    (fun w => codeTheta C w - codeTheta C (dilate p w))

theorem up_thetaVector (C : TypeII k) (hk : k = 4 ∨ k = 8) :
    upVector p (thetaVector p C) z =
      Gunji.Trivial.M p ((p:ℂ)^k) 1 *ᵥ thetaVector p C z := by
  simp only [thetaVector,codeTheta_eq_E C hk]
  exact up_holomorphicVector p z (by omega : 3 ≤ k)

theorem up_entire_dilate (s : ℂ) :
    up p (fun w => entire (dilate p w) s) z = entire z s := by
  have hp := pne p
  have h (b : ZMod p) : dilate p (digit p z b) = ModularGroup.T ^ (b.val:ℤ) • z := by
    apply UpperHalfPlane.ext
    rw [modular_T_zpow_smul,coe_vadd]
    change (p:ℂ) * (((z:ℂ) + b.val)/p) = (((b.val:ℤ):ℝ):ℂ) + (z:ℂ)
    rw [mul_div_cancel₀ _ hp,Int.cast_natCast,Complex.ofReal_natCast,add_comm]
  simp only [up,h,entire_smul,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp

def analyticVector (s : ℂ) : ℍ → Fin 2 → ℂ :=
  oldVector p (fun w => entire (dilate p w) s)
    (fun w => (p:ℂ)^s * stabilized p w s)

private theorem reflected_factor (s : ℂ) :
    (p:ℂ)^s * (p:ℂ)^(s-1) = (p:ℂ)^(2*s) / p := by
  have hp := pne p
  rw [cpow_sub _ _ hp,cpow_one,← mul_div_assoc,← cpow_add _ _ hp,two_mul]

theorem up_analyticVector (s : ℂ) :
    (p:ℂ)^s • upVector p (analyticVector p s) z =
      Gunji.Trivial.M p ((p:ℂ)^(2*s)) 1 *ᵥ analyticVector p s z := by
  have hp := pne p
  have hn : (p:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp)
  apply oldVector_action
  · rw [up_entire_dilate,stabilized,cpow_neg,mul_sub,mul_inv_cancel_left₀ hn,add_sub_cancel]
  rw [up_const_mul,up_stabilized,← reflected_factor p s]
  ring

def ramifiedVector (χ : ZMod p → ℂ) (s : ℂ) (z : ℍ) : Fin 2 → ℂ :=
  ![cuspB p χ z s,cuspA p χ z s]

theorem up_ramifiedVector {χ : ZMod p → ℂ} {G : ℂ} (h : FourierTwist p χ G) (s : ℂ) :
    (p:ℂ)^s • upVector p (ramifiedVector p χ s) z =
      Gunji.M p ((p:ℂ)^(2*s)) (χ (-1)) 1 *ᵥ ramifiedVector p χ s z := by
  have hp := pne p
  have hn : (p:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp)
  funext i
  fin_cases i
  · change (p:ℂ)^s * up p (fun w => cuspB p χ w s) z = _
    rw [h.up_B z,cpow_neg,mul_inv_cancel_left₀ hn]
    simp [mulVec,dotProduct,Fin.sum_univ_two,ramifiedVector,Gunji.entry,Gunji.τ]
  change (p:ℂ)^s * up p (fun w => cuspA p χ w s) z = _
  rw [h.up_A z,← mul_assoc,reflected_factor]
  simp [mulVec,dotProduct,Fin.sum_univ_two,ramifiedVector,Gunji.entry,Gunji.τ]

end RamifiedSiegelSeries.Elliptic

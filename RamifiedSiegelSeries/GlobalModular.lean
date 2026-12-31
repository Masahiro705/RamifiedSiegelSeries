module

public import RamifiedSiegelSeries.GlobalUp
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs

/-!
# Automorphy of the completed Eisenstein series and both stabilizations

Covariance of the height permutes all integral rows, so the theta kernel
and its regularized Mellin transform are invariant even at the exceptional
parameters. The matrix conjugating the dilation is integral on Γ₀(p).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups

variable (γ : SL(2, ℤ)) (z : ℍ)

theorem height_smul (v : Coord) : height (γ • z) v = height z (v ᵥ* γ) := by
  have h := EisensteinSeries.eisSummand_SL2_apply (-1) v γ z
  simp only [EisensteinSeries.eisSummand,neg_neg,zpow_one,_root_.zpow_neg] at h
  rw [height,height,h,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,
    norm_mul,norm_inv,mul_pow,inv_pow]
  have hd := norm_ne_zero_iff.mpr (denom_ne_zero γ z)
  field_simp

def rowEquiv : Coord ≃ Coord where
  toFun v := v ᵥ* γ
  invFun v := v ᵥ* (γ⁻¹ : SL(2, ℤ))
  left_inv v := by
    simp_rw [vecMul_vecMul,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
      SpecialLinearGroup.coe_one,vecMul_one]
  right_inv v := by
    simp_rw [vecMul_vecMul,← SpecialLinearGroup.coe_mul,inv_mul_cancel,
      SpecialLinearGroup.coe_one,vecMul_one]

theorem theta_smul : theta (γ • z) = theta z := by
  funext t
  simp only [theta,gauss,height_smul]
  exact (rowEquiv γ).tsum_eq (fun v => (gauss z t v : ℂ))

theorem thetaPair_smul : thetaPair (γ • z) = thetaPair z := by
  unfold thetaPair
  congr 1 <;> exact theta_smul γ z

theorem completed_smul (s : ℂ) : completed (γ • z) s = completed z s := by
  rw [completed,thetaPair_smul,completed]

theorem entire_smul (s : ℂ) : entire (γ • z) s = entire z s := by
  rw [entire,thetaPair_smul,entire]

variable {γ} {p : ℕ} [NeZero p]

theorem dilate_smul (hγ : γ ∈ Gamma0 p) :
    ∃ δ : SL(2, ℤ), ∀ w : ℍ, dilate p (γ • w) = δ • dilate p w := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma0_mem.mp hγ)
  let δ : SL(2, ℤ) :=
    ⟨!![γ 0 0,(p:ℤ)*γ 0 1;c,γ 1 1],by
      have hg := γ.property
      rw [det_fin_two,hc] at hg
      simp only [det_fin_two,of_apply,cons_val_zero,cons_val_one]
      convert hg using 1
      ring⟩
  refine ⟨δ,fun w => ?_⟩
  apply UpperHalfPlane.ext
  change (p:ℂ) * ↑(γ • w) = _
  rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply,hc]
  simp [δ,dilate]
  ring

theorem entire_dilate_smul (hγ : γ ∈ Gamma0 p) (s : ℂ) :
    entire (dilate p (γ • z)) s = entire (dilate p z) s := by
  obtain ⟨δ,hδ⟩ := dilate_smul hγ
  rw [hδ,entire_smul]

theorem stabilized_smul (hγ : γ ∈ Gamma0 p) (s : ℂ) :
    stabilized p (γ • z) s = stabilized p z s := by
  rw [stabilized,entire_smul,entire_dilate_smul z hγ,stabilized]

theorem partner_smul [Fact p.Prime] (hγ : γ ∈ Gamma0 p) (s : ℂ) :
    partner p (γ • z) s = partner p z s := by
  rw [partner,entire_smul,entire_dilate_smul z hγ,partner]


/-- The Fricke involution on the upper half plane. -/
def fricke (p : ℕ) [NeZero p] (z : ℍ) : ℍ := ModularGroup.S • dilate p z

theorem dilate_fricke : dilate p (fricke p z) = ModularGroup.S • z := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  apply UpperHalfPlane.ext
  simp only [dilate,fricke,modular_S_smul]
  field_simp

theorem fricke_involution : fricke p (fricke p z) = z := by
  rw [fricke,dilate_fricke]
  apply UpperHalfPlane.ext
  simp only [modular_S_smul]
  simp

theorem fricke_stabilized (s : ℂ) :
    stabilized p (fricke p z) s = entire (dilate p z) s - (p:ℂ)^(-s) * entire z s := by
  rw [stabilized,dilate_fricke,fricke,entire_smul,entire_smul]

end RamifiedSiegelSeries.Elliptic

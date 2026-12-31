module

public import RamifiedSiegelSeries.GlobalTheta
public import RamifiedSiegelSeries.GlobalUp
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# The holomorphic oldforms under U(p)

The row sum for the holomorphic Eisenstein series splits according to
divisibility of the first coordinate. The same digit representatives
as in the real analytic computation give a bijection on the free rows.
This also computes U(p) on the Construction A theta series in ranks
eight and sixteen.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex EisensteinSeries Finset
open scoped UpperHalfPlane

variable (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 3 ≤ k) (z : ℍ)

private theorem E_rows : HasSum (fun v : Coord => eisSummand k v z)
    (riemannZeta k * 2 * ModularForm.E hk z) := by
  have h := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z
  have he : ModularForm.E hk z = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k z := rfl
  rw [he,← mul_assoc,mul_assoc (riemannZeta k) 2 (1/2),
    show (2:ℂ)*(1/2)=1 by norm_num,mul_one,← h]
  exact (summable_eisSummand hk z).hasSum

private theorem zeta_two_ne (hk : 3 ≤ k) : riemannZeta k * 2 ≠ 0 := by
  apply mul_ne_zero _ two_ne_zero
  apply riemannZeta_ne_zero_of_one_lt_re
  norm_cast
  omega

theorem free_E_rows : HasSum (fun v : FreeRow p => eisSummand k v.val z)
    (riemannZeta k * 2 * (ModularForm.E hk z - ModularForm.E hk (dilate p z))) := by
  let e := Equiv.ofBijective _ (scale_bijective p)
  have h0 : HasSum (fun v : rowsAt p => eisSummand k v.val z)
      (riemannZeta k * 2 * ModularForm.E hk (dilate p z)) := by
    apply e.hasSum_iff.mp
    refine (E_rows hk (dilate p z)).congr_fun (fun v => ?_)
    change eisSummand k (scale p v).val z = _
    simp [scale,dilate,eisSummand,mul_assoc,mul_left_comm]
  have h := E_rows hk z
  have hh := h.summable.tsum_subtype_add_tsum_subtype_compl (rowsAt p)
  rw [h0.tsum_eq,h.tsum_eq] at hh
  rw [mul_sub,← hh,add_sub_cancel_left]
  exact (h.summable.subtype (fun v => v ∈ (rowsAt p)ᶜ)).hasSum

private def shear (a : ℤ) : Coord ≃ Coord where
  toFun v := ![v 0,v 0 * a + v 1]
  invFun v := ![v 0,v 1 - v 0 * a]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

theorem E_dilate_digit (b : ZMod p) :
    ModularForm.E hk (dilate p (digit p z b)) = ModularForm.E hk z := by
  apply mul_left_cancel₀ (zeta_two_ne hk)
  apply (E_rows hk _).unique
  refine ((shear b.val).hasSum_iff.mpr (E_rows hk z)).congr_fun (fun v => ?_)
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [Function.comp_apply,eisSummand,dilate,digit,shear,Equiv.coe_fn_mk,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_div_cancel₀ _ hp]
  congr 1
  ring

theorem up_E_dilate :
    up p (fun w => ModularForm.E hk (dilate p w)) z = ModularForm.E hk z := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [up,E_dilate_digit,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp

private theorem eis_digit (b : ZMod p) (v : FreeRow p) :
    eisSummand k v.val (digit p z b) = (p:ℂ)^k * eisSummand k (pushDigit (b,v)).val z := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have he : (pushDigit (b,v)).val 0 * (z:ℂ) + (pushDigit (b,v)).val 1 =
      (p:ℂ) * (v.val 0 * (digit p z b : ℂ) + v.val 1) := by
    simp only [pushDigit,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Int.cast_add,Int.cast_mul,Int.cast_natCast]
    change _ = (p:ℂ) * (v.val 0 * (((z:ℂ)+b.val)/p) + v.val 1)
    field_simp
    ring
  rw [eisSummand,eisSummand,he,mul_zpow,zpow_neg (p:ℂ),zpow_natCast,
    mul_inv_cancel_left₀ (pow_ne_zero _ hp)]

theorem E_digit_sum :
    ∑ b : ZMod p, (ModularForm.E hk (digit p z b) - ModularForm.E hk z) =
      (p:ℂ)^k * (ModularForm.E hk z - ModularForm.E hk (dilate p z)) := by
  let e := Equiv.ofBijective _ (pushDigit_bijective p)
  have h := e.hasSum_iff.mpr ((free_E_rows p hk z).mul_left ((p:ℂ)^k))
  apply mul_left_cancel₀ (zeta_two_ne hk)
  rw [Finset.mul_sum,mul_left_comm (riemannZeta k * 2) ((p:ℂ)^k)]
  apply HasSum.unique (hasSum_fintype _)
  refine h.prod_fiberwise (fun b => ?_)
  rw [← E_dilate_digit p hk z b]
  exact (free_E_rows p hk (digit p z b)).congr_fun
    (fun v => (eis_digit (k := k) p z b v).symm)

theorem up_E :
    up p (ModularForm.E hk) z = (1+(p:ℂ)^(k-1)) * ModularForm.E hk z -
      (p:ℂ)^(k-1) * ModularForm.E hk (dilate p z) := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h := E_digit_sum p hk z
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    show (p:ℂ)^k = (p:ℂ)^(k-1) * p by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at h
  rw [up,div_eq_iff hp]
  linear_combination h

theorem up_codeTheta (C : TypeII k) (h : k = 4 ∨ k = 8) :
    up p (codeTheta C) z = (1+(p:ℂ)^(k-1)) * codeTheta C z -
      (p:ℂ)^(k-1) * codeTheta C (dilate p z) := by
  rw [funext (codeTheta_eq_E C h),up_E]

theorem up_codeTheta_dilate (C : TypeII k) (h : k = 4 ∨ k = 8) :
    up p (fun w => codeTheta C (dilate p w)) z = codeTheta C z := by
  simp only [codeTheta_eq_E C h]
  exact up_E_dilate p (by omega : 3 ≤ k) z

theorem up_E_stabilized :
    up p (fun w => ModularForm.E hk w - ModularForm.E hk (dilate p w)) z =
      (p:ℂ)^(k-1) * (ModularForm.E hk z - ModularForm.E hk (dilate p z)) := by
  have h := up_E p hk z
  have h' := up_E_dilate p hk z
  unfold up at *
  rw [sum_sub_distrib,sub_div,h,h']
  ring

theorem up_E_ordinary :
    up p (fun w => ModularForm.E hk w - (p:ℂ)^(k-1) * ModularForm.E hk (dilate p w)) z =
      ModularForm.E hk z - (p:ℂ)^(k-1) * ModularForm.E hk (dilate p z) := by
  have h := up_E p hk z
  have h' := up_E_dilate p hk z
  unfold up at *
  rw [sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc,h,h']
  ring

end RamifiedSiegelSeries.Elliptic

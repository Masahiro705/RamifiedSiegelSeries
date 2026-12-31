module

public import RamifiedSiegelSeries.GlobalTwistAction
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Primitive rows and the global L-factor

Splitting the integer rows by their gcd factors out a Dirichlet
series in 2s. The zero row contributes zero, and both orientations of
each primitive row are retained.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex EisensteinSeries
open scoped UpperHalfPlane

def primitiveSum (z : ℍ) (a : Coord → ℂ) (s : ℂ) :=
  ∑' v : gammaSet 1 1 0, a v.val * term z s v.val

section
variable (z : ℍ) {s : ℂ}

theorem height_multiple (n : ℕ) (v : Coord) :
    height z (n • v) = (n:ℝ)^2 * height z v := by
  simp only [height,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    mul_assoc,← mul_add,norm_mul,Complex.norm_natCast,mul_pow,mul_div_assoc]

theorem term_multiple (s : ℂ) (n : ℕ) (v : Coord) :
    term z s (n • v) = term z s v / (n:ℂ)^(2*s) := by
  have he : (n:ℂ)^(2*s) = ((n:ℂ)^2)^s := by
    simpa only [Nat.cast_ofNat] using Complex.natCast_cpow_natCast_mul n 2 s
  rw [term,term,height_multiple,ofReal_mul,ofReal_mul_cpow (sq_nonneg _),
    ofReal_pow,ofReal_natCast,he,mul_comm _ ((height z v : ℂ)^s),div_div]

theorem gcd_factorization (a : Coord → ℂ) (w : ℕ → ℂ)
    (ha : ∀ v, ‖a v‖ ≤ 1) (hw : ∀ n v, a (n • v) = w n * a v) (hs : 1 < s.re) :
    twistedSum z a s = (∑' n : ℕ, w n / (n:ℂ)^(2*s)) * primitiveSum z a s := by
  have h := gammaSetDivGcdSigmaEquiv.symm.summable_iff.mpr (sum_twist z hs ha).summable
  rw [twistedSum,← gammaSetDivGcdSigmaEquiv.symm.tsum_eq,← tsum_mul_right]
  have h' := h.tsum_sigma
  simp only [Function.comp_apply,gammaSetDivGcdSigmaEquiv_symm_eq] at h'
  simp only [gammaSetDivGcdSigmaEquiv_symm_eq]
  rw [h']
  refine tsum_congr fun n => ?_
  have e (v : gammaSet 1 n 0) :
      a v.val * term z s v.val =
        w n / (n:ℂ)^(2*s) * (a (divIntMap n v) * term z s (divIntMap n v)) := by
    nth_rw 1 2 [gammaSet_eq_gcd_mul_divIntMap v.property]
    rw [hw,term_multiple]
    ring
  rcases eq_or_ne n 0 with rfl | hn
  · have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
    simp [e,Complex.zero_cpow (mul_ne_zero (two_ne_zero' ℂ) hs0)]
  let _ : NeZero n := ⟨hn⟩
  simp_rw [e]
  rw [tsum_mul_left,primitiveSum,← (gammaSetDivGcdEquiv n).tsum_eq]
  rfl

theorem completed_primitive (hs : 1 < s.re) :
    completed z s = riemannZeta (2*s) * primitiveSum z 1 s := by
  have h2 : 1 < (2*s).re := by rw [two_mul,add_re];linarith
  have h := gcd_factorization z 1 1 (by simp) (by simp) hs
  simpa only [twistedSum,Pi.one_apply,one_mul,(completed_sum z hs).tsum_eq,
    zeta_eq_tsum_one_div_nat_cpow h2] using h

end

variable (p : ℕ) [Fact p.Prime] (χ : ZMod p → ℂ) (z : ℍ) {s : ℂ} (hm : ∀ x y, χ (x*y) = χ x * χ y)
include hm

theorem twist_norm_le_one (x : ZMod p) : ‖χ x‖ ≤ 1 := by
  have he (m : ℕ) : χ (x^(m+1)) = χ x ^ (m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ x (m+1),hm,ih,pow_succ (χ x) (m+1)]
  have h := he (p-1)
  rw [Nat.sub_add_cancel ((Fact.out : p.Prime).pos),ZMod.pow_card] at h
  by_contra! hx
  have hlt := pow_lt_pow_right₀ hx (Fact.out : p.Prime).one_lt
  rw [pow_one,← norm_pow,← h] at hlt
  exact (lt_irrefl _) hlt

theorem leftTwist_primitive (hs : 1 < s.re) :
    twistedSum z (leftTwist p χ) s =
      (∑' n : ℕ, χ n / (n:ℂ)^(2*s)) * primitiveSum z (leftTwist p χ) s := by
  apply gcd_factorization z (leftTwist p χ) (fun n => χ n)
    (fun _ => twist_norm_le_one p χ hm _) _ hs
  intro n v
  simp only [leftTwist,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,hm]

theorem rightTwist_primitive (hs : 1 < s.re) :
    twistedSum z (rightTwist p χ) s =
      (∑' n : ℕ, χ n / (n:ℂ)^(2*s)) * primitiveSum z (rightTwist p χ) s := by
  apply gcd_factorization z (rightTwist p χ) (fun n => χ n)
    (fun _ => twist_norm_le_one p χ hm _) _ hs
  intro n v
  simp only [rightTwist,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,hm]

omit hm in
theorem rightTwist_fricke (s : ℂ) :
    twistedSum (dilate p (fricke p z)) (rightTwist p χ) s = twistedSum z (leftTwist p χ) s := by
  rw [dilate_fricke,twistedSum,twistedSum,← (rowEquiv ModularGroup.S).tsum_eq
    (fun v => leftTwist p χ v * term z s v)]
  refine tsum_congr (fun v => ?_)
  have he : (rowEquiv ModularGroup.S v) 0 = v 1 := by
    simp [rowEquiv,ModularGroup.S]
    rfl
  rw [leftTwist,he,rightTwist,term,term,height_smul]
  rfl

omit hm in
theorem leftTwist_fricke (s : ℂ) :
    twistedSum (fricke p z) (leftTwist p χ) s = twistedSum (dilate p z) (rightTwist p χ) s := by
  rw [← rightTwist_fricke,fricke_involution]

end RamifiedSiegelSeries.Elliptic

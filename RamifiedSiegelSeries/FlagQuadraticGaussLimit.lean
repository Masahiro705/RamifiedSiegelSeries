module

public import RamifiedSiegelSeries.GlobalGauss
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven

/-!
# Quadratic Gauss sums as radial limits of Jacobi's theta function

Split the integers into residue classes, and invert the shifted
one-dimensional Gaussian in each class. The resulting finite sum
converges term by term to the quadratic Gauss sum with positive phase.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.GaussLimit
open Real Complex HurwitzZeta Filter Topology

variable (p : ℕ) [Fact p.Prime]

theorem sum_sq (h2 : p ≠ 2) :
    ∑ a : ZMod p, ZMod.stdAddChar (a^2) = gaussFactor p := by
  have hs : ZMod.stdAddChar (N := p) ≠ 1 := by
    simpa using ZMod.isPrimitive_stdAddChar p one_ne_zero
  have h := AddChar.sum_eq_zero_of_ne_one hs
  rw [← Finset.sum_fiberwise Finset.univ (fun a : ZMod p => a^2),gaussFactor,gaussSum,
    ← add_zero (∑ a : ZMod p, legendreChar p a * ZMod.stdAddChar a),← h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := quadraticChar_card_sqrts (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n]) j
  have he : ((Finset.univ.filter (fun a : ZMod p => a^2 = j)).card : ℂ) =
      legendreChar p j + 1 := by
    rw [legendreChar_apply,legendre]
    rw [show Finset.univ.filter (fun a : ZMod p => a^2 = j) = {a : ZMod p | a^2=j}.toFinset from by ext; simp]
    exact_mod_cast e
  rw [← one_mul (ZMod.stdAddChar j)] -- normalize the constant after counting
  calc
    _ = ∑ _a ∈ Finset.univ.filter (fun a : ZMod p => a^2 = j), ZMod.stdAddChar j := by
      exact Finset.sum_congr rfl fun a ha => congrArg _ (Finset.mem_filter.mp ha).2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,he]; ring

def row (x : ZMod p × ℤ) : ℤ := x.1.val + (p:ℤ)*x.2

theorem row_mod (x : ZMod p × ℤ) : (row p x : ZMod p) = x.1 := by simp [row]

theorem row_bijective : Function.Bijective (row p) := by
  constructor
  · rintro ⟨a,k⟩ ⟨b,l⟩ he
    have ha : a = b := by rw [← show (row p (a,k) : ZMod p) = a from row_mod p _,he,row_mod]
    subst b
    dsimp [row] at he
    exact Prod.ext rfl (mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast (NeZero.ne p))
      (add_left_cancel he))
  · intro n
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n-(n:ZMod p).val) p).mp (by simp)
    exact ⟨(n,k),by dsimp [row]; rw [← hk]; ring⟩

def tau (t : ℝ) : ℂ := 2/(p:ℂ)+I/((p:ℂ)^2*t)

theorem tau_im {t : ℝ} (ht : 0 < t) : 0 < (tau p t).im := by
  rw [tau,← ofReal_natCast p,← ofReal_ofNat,← ofReal_div,← ofReal_pow,← ofReal_mul,
      add_im,ofReal_im,div_ofReal_im,I_im,zero_add]
  have := NeZero.pos p
  positivity

private theorem row_term {t : ℝ} (ht : 0 < t) (a : ZMod p) (n : ℤ) :
    cexp (π*I*(row p (a,n):ℂ)^2*tau p t) =
      ZMod.stdAddChar (a^2) * (Real.exp (-π * ((n:ℝ)+a.val/p)^2 * (1/t)) : ℂ) := by
  have he : a^2 = (((row p (a,n))^2 : ℤ) : ZMod p) := by rw [Int.cast_pow,row_mod]
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [he,ZMod.stdAddChar_coe,ofReal_exp,← Complex.exp_add]
  apply congrArg Complex.exp
  dsimp [row,tau]
  push_cast
  field_simp
  ring_nf
  simp [I_sq]
  ring

theorem theta_sum {t : ℝ} (ht : 0 < t) :
    jacobiTheta (tau p t) =
      ∑ a : ZMod p, ZMod.stdAddChar (a^2) * (evenKernel ((a.val:ℝ)/(p:ℝ)) (1/t) : ℂ) := by
  have h := hasSum_jacobiTheta₂_term 0 (tau_im p ht)
  simp only [jacobiTheta₂_term,mul_zero,zero_add,← jacobiTheta_eq_jacobiTheta₂] at h
  let e := Equiv.ofBijective _ (row_bijective p)
  have he := e.hasSum_iff.mpr h
  rw [← he.tsum_eq,he.summable.tsum_prod,tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm := (Complex.hasSum_ofReal.mpr
    (hasSum_int_evenKernel ((a.val:ℝ)/(p:ℝ)) (one_div_pos.mpr ht))).mul_left
      (ZMod.stdAddChar (a^2))
  exact (hm.congr_fun (row_term p ht a)).tsum_eq

theorem theta_normalized {t : ℝ} (ht : 0 < t) :
    jacobiTheta (tau p t) / (t:ℂ)^(1/2:ℂ) =
      ∑ a : ZMod p, ZMod.stdAddChar (a^2) * (cosKernel ((a.val:ℝ)/(p:ℝ)) t : ℂ) := by
  rw [theta_sum p ht,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [evenKernel_functional_equation,one_div_one_div,one_div,one_div,Real.inv_rpow ht.le,inv_inv,
    ofReal_mul,ofReal_cpow ht.le,ofReal_div,ofReal_one,ofReal_ofNat]
  have hn := Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ht.ne') :
    (t:ℂ) ≠ 0 ∨ (1/2:ℂ) = 0)
  field_simp

theorem cos_tendsto (a : UnitAddCircle) : Tendsto (cosKernel a) atTop (𝓝 1) := by
  obtain ⟨r,hr,h⟩ := isBigO_atTop_cosKernel_sub a
  exact tendsto_sub_nhds_zero_iff.mp (h.trans_tendsto
    (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hr)).mpr
      tendsto_id)))

theorem gauss_limit (h2 : p ≠ 2) :
    Tendsto (fun t : ℝ => jacobiTheta (tau p t) / (t:ℂ)^(1/2:ℂ)) atTop (𝓝 (gaussFactor p)) := by
  have h (a : ZMod p) : Tendsto (fun t => ZMod.stdAddChar (a^2) *
      (cosKernel ((a.val:ℝ)/(p:ℝ)) t : ℂ)) atTop (𝓝 (ZMod.stdAddChar (a^2))) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp
      (cos_tendsto ((a.val:ℝ)/(p:ℝ)))).const_mul (ZMod.stdAddChar (a^2))
  rw [← sum_sq p h2]
  exact (tendsto_finsetSum Finset.univ (fun a _ => h a)).congr'
    ((eventually_gt_atTop 0).mono fun _ ht => (theta_normalized p ht).symm)

end RamifiedSiegelSeries.Elliptic.GaussLimit

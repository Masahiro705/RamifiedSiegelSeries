module

public import RamifiedSiegelSeries.FlagBinaryMellin

/-!
# Uniform bounds in the binary flag variables

The constants depend on p and the strip, independently of the chosen
basis and of the shape of the underlying lattice.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex MeasureTheory Set Filter
open scoped UpperHalfPlane Topology

variable (p : ℕ) [Fact p.Prime] (z : ℍ) {m t : ℝ} {s : ℂ}

namespace Majorant

theorem dilate_moment (hm : 1 < m) :
    ‖completed (dilate p z) m‖ ≤ (p:ℝ)^m * ‖completed z m‖ := by
  have hu := moment p z hm
  let u (t : ℝ) := (t:ℂ)^((m:ℂ)-1) • kernel p z t
  have iu : Integrable u (volume.restrict (Ioi 0)) := hu.1
  have eu : (∫ t in Ioi (0:ℝ), u t) = _ := hu.2
  have h := norm_integral_le_of_norm_le (f := fun t : ℝ =>
      (t:ℂ)^((m:ℂ)-1) • (theta (dilate p z) t - 1)) iu.re (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold u
    rw [RCLike.re_to_complex,re_kernel p z _ ht' ht',norm_smul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re,ofReal_re]
    exact mul_le_mul_of_nonneg_left (sublattice_le p z ht') (by positivity))
  rw [integral_re iu,eu,RCLike.re_to_complex] at h
  have hd : HasMellin (fun t => theta (dilate p z) t - 1) m (completed (dilate p z) m) :=
    (thetaPair (dilate p z)).hasMellin (by simpa [thetaPair] using hm)
  rw [← hd.2]
  refine h.trans ?_
  simpa only [norm_mul,norm_natCast_cpow_of_pos (NeZero.pos p),ofReal_re] using
    re_le_norm ((p:ℂ)^(m:ℂ)*completed z m)

theorem pair_strip (P : WeakFEPair ℂ) (hk : P.k = 1)
    (hf : ∀ t : ℝ, 0 < t → ‖P.f t‖ ≤ ‖kernel p z t‖)
    (hg : ∀ t : ℝ, 0 < t → ‖P.g t‖ ≤ ‖kernel p z t‖)
    (hm : 1 < m) (hl : 1-m ≤ s.re) (hr : s.re ≤ m) :
    ‖mellin P.f s‖ ≤ (1+‖P.ε‖) * ((p:ℝ)^m * ‖completed z m‖) := by
  refine strip p z P.f (norm_nonneg _) hf ?_ hm hl hr
  intro t ht
  have he := P.h_feq t⁻¹ (inv_pos.mpr ht)
  rw [one_div,inv_inv,hk,Real.rpow_one] at he
  rw [he,norm_smul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_left (hg _ (inv_pos.mpr ht)) (by positivity)

theorem first (t : ℝ) (ht : 0 < t) :
    ‖scaled z (leftTwist p (legendre p)) p t‖ ≤ ‖kernel p z t‖ :=
  twist_le z (a := leftTwist p (legendre p)) (fun _ => twist_norm_le_one p _ (legendre_mul p) _)
    (by simp [leftTwist]) (div_pos ht (Nat.cast_pos.mpr (NeZero.pos p)))

theorem second (t : ℝ) (ht : 0 < t) :
    ‖twisted (dilate p z) (rightTwist p (legendre p)) t‖ ≤ ‖kernel p z t‖ :=
  (twist_le (dilate p z) (a := rightTwist p (legendre p))
    (fun _ => twist_norm_le_one p _ (legendre_mul p) _)
    (by simp [rightTwist]) ht).trans (sublattice_le p z ht)

def loss (m : ℝ) := ‖1/(m:ℂ)‖ + ‖1/(1-(m:ℂ))‖

theorem loss_nonneg (m : ℝ) : 0 ≤ loss m := by unfold loss; positivity

theorem difference (m : ℝ) :
    ‖completed z m - (thetaPair z).Λ₀ m‖ ≤ loss m := by
  rw [completed_eq,show (thetaPair z).Λ₀ m - 1/(m:ℂ) - 1/(1-(m:ℂ)) - (thetaPair z).Λ₀ m =
    -(1/(m:ℂ) + 1/(1-(m:ℂ))) by ring,norm_neg]
  exact norm_add_le _ _

theorem ordinary (m : ℝ) :
    ‖completed z m‖ ≤ (1+loss m) * (‖(thetaPair z).Λ₀ m‖ + 1) := by
  have h := norm_sub_norm_le (completed z m) ((thetaPair z).Λ₀ m)
  have h' := h.trans (difference z m)
  nlinarith [mul_nonneg (loss_nonneg m) (norm_nonneg ((thetaPair z).Λ₀ m))]

def coeff (p : ℕ) (m : ℝ) (c : ℂ) := (p:ℝ)^m * ((1+‖c‖) * ((p:ℝ)^m * (1+loss m)))

theorem coeff_nonneg (p : ℕ) (m : ℝ) (c : ℂ) : 0 ≤ coeff p m c := by
  have := loss_nonneg m
  unfold coeff
  positivity

theorem bound {x c : ℂ} (hl : 1-m ≤ s.re)
    (hx : ‖x‖ ≤ (1+‖c‖) * ((p:ℝ)^m * ‖completed z m‖)) :
    ‖(p:ℂ)^(-s)*x‖ ≤ coeff p m c * (‖(thetaPair z).Λ₀ m‖ + 1) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt.le
  rw [norm_mul,norm_natCast_cpow_of_pos (NeZero.pos p),neg_re,coeff,mul_assoc,
    mul_assoc (1+‖c‖),mul_assoc ((p:ℝ)^m)]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) (hx.trans ?_)
    (norm_nonneg _) (by positivity)
  gcongr
  exact ordinary z m

def dilateCoeff (p : ℕ) (m : ℝ) := 2*((p:ℝ)^m * (1+loss m) + loss m)

theorem dilateCoeff_nonneg (p : ℕ) (m : ℝ) : 0 ≤ dilateCoeff p m := by
  have := loss_nonneg m
  unfold dilateCoeff
  positivity

end Majorant

open Majorant

def stripConst (m : ℝ) : ℝ :=
  coeff p m ((p:ℂ) / gaussFactor p) + coeff p m ((p:ℂ) / gaussFactor p)⁻¹ + dilateCoeff p m

theorem stripConst_nonneg (m : ℝ) : 0 ≤ stripConst p m :=
  add_nonneg (add_nonneg (coeff_nonneg _ _ _) (coeff_nonneg _ _ _)) (dilateCoeff_nonneg _ _)

theorem cuspA_strip (h2 : p ≠ 2) (hm : 1 < m) (hl : 1-m ≤ s.re) (hr : s.re ≤ m) :
    ‖cuspA p (legendre p) z s‖ ≤ stripConst p m * (‖(thetaPair z).Λ₀ m‖ + 1) := by
  have h := pair_strip p z ((legendre_fourier p h2).pair z) rfl (first p z) (second p z) hm hl hr
  refine (bound p z hl h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (coeff_nonneg _ _ _))
    (dilateCoeff_nonneg _ _)

theorem cuspB'_strip (h2 : p ≠ 2) (hm : 1 < m) (hl : 1-m ≤ s.re) (hr : s.re ≤ m) :
    ‖cuspB' p z s‖ ≤ stripConst p m * (‖(thetaPair z).Λ₀ m‖ + 1) := by
  have h := pair_strip p z ((legendre_fourier p h2).pair z).symm rfl
    (second p z) (first p z) hm hl hr
  refine (bound p z hl h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (coeff_nonneg _ _ _))
    (dilateCoeff_nonneg _ _)

theorem dilate_strip (hm : 1 < m) (hl : 1-m ≤ s.re) (hr : s.re ≤ m) :
    ‖(thetaPair (dilate p z)).Λ₀ s‖ ≤ stripConst p m * (‖(thetaPair z).Λ₀ m‖ + 1) := by
  have h := norm_sub_norm_le ((thetaPair (dilate p z)).Λ₀ m) (completed (dilate p z) m)
  rw [norm_sub_rev] at h
  have h' := h.trans (difference (dilate p z) m)
  have hp := (dilate_moment p z hm).trans
    (mul_le_mul_of_nonneg_left (ordinary z m) (by positivity))
  refine (regular_strip (dilate p z) hl hr).trans ?_
  refine le_trans (b := dilateCoeff p m * (‖(thetaPair z).Λ₀ m‖ + 1)) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (add_nonneg (coeff_nonneg _ _ _) (coeff_nonneg _ _ _))) (by positivity))
  unfold dilateCoeff
  nlinarith [re_le_norm ((thetaPair (dilate p z)).Λ₀ m),
    mul_nonneg (loss_nonneg m) (norm_nonneg ((thetaPair z).Λ₀ m))]

end RamifiedSiegelSeries.Elliptic

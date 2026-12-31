module

public import RamifiedSiegelSeries.GlobalDegreeTwo
public import RamifiedSiegelSeries.GlobalFlagShape

/-! # Integrable majorants for the simple-root continuation in degree two -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Real
open scoped UpperHalfPlane
variable (g : Sp 2 ℝ) (δ : Sp 2 ℤ) {m : ℝ}

def arch (a : ℂ) := (π:ℂ)^(-a) * Gamma a

theorem term_norm {a : ℂ} (ha : 1 < a.re) (z : ℍ) (v : Elliptic.Coord) :
    ‖Elliptic.term z a v‖ = ‖arch a‖ * (1 / Elliptic.height z v ^ a.re) := by
  rw [Elliptic.term,norm_div,mul_one_div,arch]
  by_cases hv : v = 0
  · rw [hv,Elliptic.height_zero,ofReal_zero,Complex.zero_cpow (ne_zero_of_one_lt_re ha),
      Real.zero_rpow (show a.re ≠ 0 by linarith),norm_zero]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (Elliptic.height_pos z hv)]

theorem shape_absolute {a : ℂ} (ha : 2 < a.re) :
    ∑' v, ‖Elliptic.term (shape g δ) a v‖ ≤
      ‖arch a‖ * (volSq δ g ^ (a.re/2) * mass g a.re) := by
  simp_rw [term_norm (show 1 < a.re by linarith)]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (shape_majorant g δ ha) (norm_nonneg _)

def polarBound (m : ℝ) := ‖1/(m:ℂ)‖ + ‖1/(1-(m:ℂ))‖

theorem shape_strip {a : ℂ} (hm : 2 < m) (hl : 1-m ≤ a.re) (hr : a.re ≤ m) :
    ‖(Elliptic.thetaPair (shape g δ)).Λ₀ a‖ ≤
      2 * (‖arch m‖ * (volSq δ g ^ (m/2) * mass g m) + polarBound m) := by
  let z := shape g δ
  have hs : 2 < (m:ℂ).re := hm
  have ht := Elliptic.completed_sum z (show 1 < (m:ℂ).re by linarith)
  have hh : ‖Elliptic.completed z m‖ ≤ ‖arch m‖ * (volSq δ g ^ (m/2) * mass g m) := by
    rw [← ht.tsum_eq]
    exact (norm_tsum_le_tsum_norm ht.summable.norm).trans (shape_absolute g δ hs)
  refine (Elliptic.regular_strip _ hl hr).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he : (Elliptic.thetaPair z).Λ₀ m =
      Elliptic.completed z m + (1/(m:ℂ) + 1/(1-(m:ℂ))) := by
    rw [Elliptic.completed_eq]
    ring
  change ((Elliptic.thetaPair z).Λ₀ m).re ≤ _
  rw [he]
  exact (re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hh (norm_add_le _ _)))

abbrev Plane := ↥(oriented 2)
def vol (v : Plane) := volSq (liftFrame v) g

theorem vol_pos (v : Plane) : 0 < vol g v := volSq_pos g _

theorem vol_summable {r : ℝ} (hr : 3/2 < r) :
    Summable (fun v => vol g v ^ (-r)) := by
  have hs := (summable_degree_two (metric_pos g) hr).mul_left
    ((Nat.factorial 2:ℝ)^r)
  refine hs.congr fun v => ?_
  change _ * height (metric g) v.val ^ (-r) = _
  nth_rw 1 [← liftFrame_spec v]
  rw [metric_height]
  change _ * ((Nat.factorial 2:ℝ) * vol g v) ^ (-r) = _
  rw [Real.mul_rpow (by positivity) (vol_pos g v).le,← mul_assoc,
    ← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero,one_mul]

def majorant (m r : ℝ) (v : Plane) :=
  vol g v ^ (-r) * (2 * (‖arch m‖ * (vol g v ^ (m/2) * mass g m) + polarBound m))

theorem majorant_summable {r : ℝ} (hm : 2 < m) (hr : 3/2 + m/2 < r) :
    Summable (majorant g m r) := by
  have hs := vol_summable g (show 3/2 < r - m/2 by linarith)
  have ht := vol_summable g (show 3/2 < r by linarith)
  refine ((hs.mul_right (2 * ‖arch m‖ * mass g m)).add
    (ht.mul_right (2 * polarBound m))).congr ?_
  intro v
  simp only [majorant,show -(r-m/2) = -r + m/2 by ring,Real.rpow_add (vol_pos g v)]
  ring

end RamifiedSiegelSeries.Spherical.Flag

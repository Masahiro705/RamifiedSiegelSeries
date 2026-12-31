module

public import RamifiedSiegelSeries.GlobalDivisorBound
public import RamifiedSiegelSeries.GlobalQuadricCount

/-!
# Absolute convergence of the genus-two global Eisenstein series

Dyadic boxes in the integral Plücker coordinates have at most
O(2^(k(3+2ε))) points. Compare each shell with the lower bound for the
positive definite metric and sum the resulting geometric progression.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Finset

def domain₂ : Set ℂ := {s | 3/2 < s.re}

namespace Quadric

theorem norm_minor_bound (v : oriented 2) (i : Choice 2) :
    ((v.val i).natAbs : ℝ) ≤ ‖realVec v.val‖ := by
  have h : ‖realVec v.val i‖ ≤ ‖realVec v.val‖ := norm_le_pi_norm _ _
  rw [realVec,Real.norm_eq_abs,← Int.cast_abs] at h
  have he : |v.val i| = ((v.val i).natAbs : ℤ) := Int.abs_eq_natAbs _
  rwa [he,Int.cast_natCast] at h

theorem norm_one_le (v : oriented 2) : 1 ≤ ‖realVec v.val‖ := by
  have h : v.val ≠ 0 := by
    rw [← liftFrame_spec]
    exact plucker_ne_zero _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change v.val i ≠ 0 at hi
  have hp : 1 ≤ (v.val i).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
  exact le_trans (by exact_mod_cast hp) (norm_minor_bound v i)

theorem dyadic (v : oriented 2) :
    ∃ k : ℕ, (2:ℝ)^k ≤ ‖realVec v.val‖ ∧ ‖realVec v.val‖ < (2:ℝ)^(k+1) := by
  have h := pow_unbounded_of_one_lt ‖realVec v.val‖ (show (1:ℝ) < 2 by norm_num)
  have hh := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he,pow_zero] at hh
    exact (hh.not_ge (norm_one_le v)).elim
  | succ k =>
    rw [he] at hh
    exact ⟨k,not_lt.mp (Nat.find_min h (by omega : k < Nat.find h)),hh⟩

def shell (v : oriented 2) := (dyadic v).choose

theorem shell_box (v : oriented 2) (i : Choice 2) :
    (v.val i).natAbs ≤ 2^(shell v+1) := by
  have h : ((v.val i).natAbs : ℝ) ≤ (2:ℝ)^(shell v+1) :=
    (norm_minor_bound v i).trans (dyadic v).choose_spec.2.le
  exact_mod_cast h

theorem shell_scale (k : ℕ) (c a K d : ℝ) (hc : 0 < c) :
    K * ((2:ℝ)^(k+1))^d * (c * ((2:ℝ)^k)^2)^(-a) =
      (K * 2^d * c^(-a)) * ((2:ℝ)^(d-2*a))^k := by
  rw [Real.mul_rpow hc.le (by positivity),← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_mul_natCast (by positivity),mul_mul_mul_comm,← Real.rpow_add (by norm_num),
    show (((k + 1 : ℕ) : ℝ) * d + (k:ℝ) * ((2:ℕ) * -a)) =
      d + (d-2*a) * (k:ℝ) from by push_cast; ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2) d]
  ring

theorem shell_bound {H : Matrix (Choice 2) (Choice 2) ℝ} {a ε K c : ℝ}
    (ha : 0 < a) (hε : 0 ≤ ε)
    (hτ : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ K * (m:ℝ)^ε)
    (hc : 0 < c) (hb : ∀ v : Vec 2, c * ‖realVec v‖^2 ≤ height H v)
    (T : Finset (oriented 2)) (k : ℕ) :
    ∑ v ∈ T with shell v = k, height H v.val ^ (-a) ≤
      ((108*K + 36) * 2^(3 + 2*ε) * c^(-a)) * ((2:ℝ)^(3+2*ε-2*a))^k := by
  refine le_trans (sum_le_sum (g := fun _ => (c * ((2:ℝ)^k)^2)^(-a)) ?_) ?_
  · intro v hv
    rw [← (mem_filter.mp hv).2]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr ha.le)
    refine le_trans ?_ (hb v.val)
    have h : (2:ℝ)^shell v ≤ ‖realVec v.val‖ := (dyadic v).choose_spec.1
    gcongr
  · rw [sum_const,nsmul_eq_mul,← shell_scale k c a _ _ hc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hn : 1 ≤ 2^(k+1) := Nat.one_le_pow _ _ (by decide)
    have he := quadric_count hε hτ hn (T.filter fun v => shell v = k)
      (fun v hv i => by rw [← (mem_filter.mp hv).2]; exact shell_box v i)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using he

end Quadric

theorem summable_degree_two {H : Matrix (Choice 2) (Choice 2) ℝ} (hH : H.PosDef)
    {a : ℝ} (ha : 3/2 < a) :
    Summable (fun v : oriented 2 => height H v.val ^ (-a)) := by
  let ε := (2*a-3)/4
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨K,hK,hτ⟩ := divisor_bound hε
  obtain ⟨c,hc,hb⟩ := height_lower_bound hH
  have hr := Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num)
    (show 3+2*ε-2*a < 0 by unfold ε; linarith)
  have hs := (summable_geometric_of_lt_one (by positivity) hr).mul_left
    ((108*K + 36) * 2^(3 + 2*ε) * c^(-a))
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (height_nonneg hH v.val) _)
    (c := ∑' k : ℕ, ((108*K + 36) * 2^(3 + 2*ε) * c^(-a)) * ((2:ℝ)^(3+2*ε-2*a))^k) ?_
  intro T
  have hi (v) (hv : v ∈ T) : Quadric.shell v ∈ T.image Quadric.shell := mem_image_of_mem _ hv
  rw [← sum_fiberwise_of_maps_to hi]
  apply le_trans (sum_le_sum fun k _ => Quadric.shell_bound (by linarith : 0 < a)
    hε.le hτ hc hb T k)
  have hk : 0 < K := by linarith
  exact hs.sum_le_tsum _ (fun _ _ => by positivity)

end RamifiedSiegelSeries.Spherical

module

public import RamifiedSiegelSeries.GlobalGroup
public import RamifiedSiegelSeries.GlobalQuadricSum

/-! # Holomorphy and the parabolic expansion on Re(s) > 3/2 -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Complex
variable {H : Matrix (Choice 2) (Choice 2) ℝ} (hH : H.PosDef)
    (w : ↥(oriented 2) → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)

include hH in
theorem degree_two_absolute {s : ℂ} (hs : s ∈ domain₂) :
    Summable (fun v : ↥(oriented 2) => summand H s v.val) := by
  change 3/2 < s.re at hs
  exact Summable.of_norm_bounded (summable_degree_two hH hs)
    (fun _ => (norm_summand hH (by linarith : 0 < s.re) _).le)

include hH hw in
theorem degree_two_diff :
    DifferentiableOn ℂ (weighted w H) domain₂ := by
  intro s hs
  obtain ⟨a,ha,h₁⟩ := exists_between (show 3/2 < s.re from hs)
  obtain ⟨b,h₂⟩ := exists_gt s.re
  let U := {z : ℂ | a < z.re ∧ z.re < b}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have ht := (summable_degree_two hH ha).add (summable_degree_two hH
    ((ha.trans h₁).trans h₂))
  have hd : DifferentiableOn ℂ (weighted w H) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun v : oriented 2 => fun z => w v * summand H z v.val) ht ?_ hU ?_
    · intro v
      refine (differentiable_const _).differentiableOn.mul
        (differentiableOn_id.neg.const_cpow (.inr ?_))
      intro z hz
      exact neg_ne_zero.mpr (ne_zero_of_one_lt_re (s := z) (by linarith [hz.1]))
    · intro v z hz
      have hv : 0 < height H v.val := by
        obtain ⟨_,δ,rfl⟩ := v
        exact height_pos hH (plucker_ne_zero δ)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hw v)).trans ?_
      rw [norm_summand hH (by linarith [hz.1] : 0 < z.re)]
      change _ ≤ height H v.val ^ (-a) + height H v.val ^ (-b)
      rcases le_total 1 (height H v.val) with h|h
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hz.1.le))
          (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_ge hv h (neg_le_neg hz.2.le))
  exact (hd.differentiableAt (hU.mem_nhds ⟨h₁,h₂⟩)).differentiableWithinAt

theorem series_eq_cosets_two (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    series g s = ∑' c : Coset 2, (volSq c.out g : ℂ)^(-s) := by
  have he (v : Vec 2) : summand (metric g) s (-v) = summand (metric g) s v := by
    have he' : (fun i => ((-v) i : ℝ)) = -(fun i => (v i : ℝ)) := by ext; simp
    simp only [summand,height,he',Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  rw [series,eisenstein,tsum_oriented (by decide : 0 < 2) _ he
    (degree_two_absolute (metric_pos g) hs),← mul_assoc,div_mul_cancel₀ _ (by norm_num),
    ← tsum_mul_left]
  exact tsum_congr fun c => metric_term g c.out s

end RamifiedSiegelSeries.Spherical

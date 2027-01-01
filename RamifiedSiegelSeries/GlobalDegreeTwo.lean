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

/-- Agreement of the general domain with the independent quadric calculation. -/
theorem domain_two_eq : domain 2 = domain₂ := by
  norm_num [domain,domain₂]

include hH hw in
theorem degree_two_diff :
    DifferentiableOn ℂ (weighted w H) domain₂ := by
  rw [← domain_two_eq]
  exact differentiableOn_weighted w hw hH

theorem series_eq_cosets_two (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    series g s = ∑' c : Coset 2, (volSq c.out g : ℂ)^(-s) := by
  rw [← domain_two_eq] at hs
  exact series_eq_cosets g (by decide) hs

end RamifiedSiegelSeries.Spherical

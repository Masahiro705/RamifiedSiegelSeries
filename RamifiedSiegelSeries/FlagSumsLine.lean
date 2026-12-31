module

public import RamifiedSiegelSeries.FlagSumsDefs
public import RamifiedSiegelSeries.FlagBinary

/-!
# The two twisted primitive series in line coordinates

Absolute convergence is inherited from the unweighted flag series.
On a given line the two coefficients are complementary: the quadratic
character on a linear form and its Fourier partner on the kernel.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Matrix
open scoped UpperHalfPlane MatrixGroups

variable (p : ℕ) [Fact p.Prime] (g : Sp 2 ℝ) {a b : ℂ}

theorem flag_weight_summable (ha : 2 < a.re) (hb : 3/2 < b.re)
    {W : Plane × Prim → ℂ} {M : ℝ} (hW : ∀ x, ‖W x‖ ≤ M) (c : ℂ) :
    Summable (fun x : Plane × Prim =>
      c * (W x * (vol g x.1:ℂ)^(-b) * (L g (exchange x).1:ℂ)^(-a))) := by
  have hs := (primitive_sum g 1 (by simp) ha hb).summable
  have hne := zetaFactor_ne (show 1 < a.re by linarith)
  have hu : Summable (fun x : Plane × Prim =>
      (vol g x.1:ℂ)^(-b) * (L g (exchange x).1:ℂ)^(-a)) := by
    refine (hs.mul_left (zetaFactor a)⁻¹).congr ?_
    rintro ⟨v,t⟩
    simp only [L,exchange_line,flagTerm,Pi.one_apply,one_mul]
    rw [← mul_assoc (riemannZeta _) (arch _)]
    exact inv_mul_cancel_left₀ hne _
  refine Summable.mul_left c ?_
  refine Summable.of_norm_bounded (hu.norm.mul_left M) fun x => ?_
  rw [mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_right (hW _) (norm_nonneg _)

private theorem line_term (a b : ℂ) (l : Line) (t : Prim) :
    (L g l:ℂ)^(-(a+b)) * Elliptic.term (lineShape g (frame l)) b t.val =
      arch b * ((vol g (exchange.symm (l,t)).1:ℂ)^(-b) * (L g l:ℂ)^(-a)) := by
  have hv : vol g (exchange.symm (l,t)).1 =
      L g l * Elliptic.height (lineShape g (frame l)) t.val :=
    plane_line g (exchange_symm_side l t)
  rw [hv,ofReal_mul,ofReal_mul_cpow (L_pos g l).le,neg_add,
    cpow_add _ _ (ofReal_ne_zero.mpr (L_pos g l).ne'),Elliptic.term,
    cpow_neg (Elliptic.height _ _:ℂ) b]
  unfold arch
  ring

variable (w : Line → ℂ) (γ : Line → SL(2,ℤ)) (hw : ∀ l, ‖w l‖ ≤ 1)

include hw in
theorem line_twist_sum (ha : 2 < a.re) (hb : 3/2 < b.re)
    (W : Elliptic.Coord → ℂ) (hW : ∀ t, ‖W t‖ ≤ 1)
    (c : ℂ) (F : Line → ℂ → ℂ) (he : ∀ l, F l b = c *
      Elliptic.primitiveSum ((γ l)⁻¹ • lineShape g (frame l)) W b) :
    HasSum (fun x : Line × Prim => c * arch b *
      (w x.1 * W (x.2.val ᵥ* γ x.1) *
        (vol g (exchange.symm x).1:ℂ)^(-b) * (L g x.1:ℂ)^(-a)))
      (2 * outer (L g) w F (a+b) b) := by
  let term := fun x : Line × Prim => c * arch b *
    (w x.1 * W (x.2.val ᵥ* γ x.1) *
      (vol g (exchange.symm x).1:ℂ)^(-b) * (L g x.1:ℂ)^(-a))
  have hs : Summable term := by
    apply exchange.summable_iff.mp
    simp only [Function.comp_def,term,Equiv.symm_apply_apply]
    refine flag_weight_summable g ha hb (M := 1) ?_ _
    intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hW _)
  refine hs.hasSum_iff.mpr ?_
  rw [hs.tsum_prod,outer,mul_div_cancel₀ _ (two_ne_zero' ℂ)]
  refine tsum_congr fun l => ?_
  rw [he,primitive_rotate,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun t => ?_
  unfold term
  linear_combination -c * w l * W (t.val ᵥ* γ l) * line_term g a b l t

section
variable (h2 : p ≠ 2)

include hw h2

-- Use the same ordering of parameters as the chart definitions.
theorem lineA_sum (ha : 2 < a.re) (hb : 3/2 < b.re) :
    HasSum (fun x : Line × Prim => Elliptic.factor p b * arch b *
      (w x.1 * Elliptic.leftTwist p (Elliptic.legendre p) (x.2.val ᵥ* γ x.1) *
        (vol g (exchange.symm x).1:ℂ)^(-b) * (L g x.1:ℂ)^(-a)))
      (2 * lineA p g w γ (a+b) b) :=
  line_twist_sum g w γ hw ha hb (Elliptic.leftTwist p (Elliptic.legendre p))
    (fun t => Elliptic.twist_norm_le_one p _ (Elliptic.legendre_mul p) (t 0))
    (Elliptic.factor p b) (fun l => Elliptic.cuspA p (Elliptic.legendre p)
      ((γ l)⁻¹ • lineShape g (frame l))) (fun _ => Elliptic.cuspA_primitive p _ h2 (by linarith))

theorem lineB_sum (ha : 2 < a.re) (hb : 3/2 < b.re) :
    HasSum (fun x : Line × Prim => Elliptic.factor p b * arch b *
      (w x.1 * Elliptic.supportedRight p (x.2.val ᵥ* γ x.1) *
        (vol g (exchange.symm x).1:ℂ)^(-b) * (L g x.1:ℂ)^(-a)))
      (2 * lineB p g w γ (a+b) b) :=
  line_twist_sum g w γ hw ha hb (Elliptic.supportedRight p) (Elliptic.supportedRight_bound p)
    (Elliptic.factor p b) (fun l => Elliptic.cuspB' p ((γ l)⁻¹ • lineShape g (frame l)))
    (fun _ => Elliptic.cuspB'_primitive p _ h2 (by linarith))

end
end RamifiedSiegelSeries.Spherical.Flag

module

public import RamifiedSiegelSeries.FlagSumsLine

/-!
# Primitive expansion of the index-p sublattice chart

The term on the open cell contains the factor p^(-2a) from the possible
common divisors of the row. Clearing both poles leaves the same base
series as in the unrestricted chart.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Matrix
open scoped UpperHalfPlane MatrixGroups
variable (p : ℕ) [Fact p.Prime] (g : Sp 2 ℝ)
    (w : Plane → ℂ) (γ : Plane → SL(2,ℤ)) (hw : ∀ v, ‖w v‖ ≤ 1)
    {a b : ℂ}

private theorem plane_inner (ha : 2 < a.re) (b : ℂ) (v : Plane) :
    (∑' t : Prim, zetaFactor a *
      (w v * Elliptic.closedCell p a (t.val ᵥ* γ v) *
        (vol g v:ℂ)^(-b) * (L g (exchange (v,t)).1:ℂ)^(-a))) =
      baseTerm g w (b+a/2) v * ((p:ℂ)^(-a) *
        Elliptic.completed (Elliptic.dilate p ((γ v)⁻¹ • shape g (liftFrame v))) a) := by
  rw [Elliptic.dilate_primitive _ _ (by linarith),primitive_rotate,← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [L,exchange_line,zetaFactor]
  have h := term_eq g w a b v t.val
  unfold flagTerm at h
  linear_combination -riemannZeta (2*a) * Elliptic.closedCell p a (t.val ᵥ* γ v) * h

private theorem polar_eq (ha : 2 < a.re) (z : ℍ) (m c : ℂ) :
    m * (c * Elliptic.completed z a) * (a * (1-a)) + c * m =
      c * (a * (1-a)) * (m * (Elliptic.thetaPair z).Λ₀ a) := by
  have hn := ne_zero_of_one_lt_re (show 1 < a.re by linarith)
  have hn' : 1-a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [← h] at ha)
  rw [Elliptic.completed_eq]
  field_simp
  ring

include hw in
theorem planeD_sum (ha : 2 < a.re) (hb : 3/2 < b.re) :
    HasSum (fun x : Plane × Prim => zetaFactor a *
      (w x.1 * Elliptic.closedCell p a (x.2.val ᵥ* γ x.1) *
        (vol g x.1:ℂ)^(-b) * (L g (exchange x).1:ℂ)^(-a)))
      (2 * ((p:ℂ)^(-a) * planeD p g w γ (b+a/2) a) / (a*(1-a))) := by
  let term := fun x : Plane × Prim => zetaFactor a *
    (w x.1 * Elliptic.closedCell p a (x.2.val ᵥ* γ x.1) *
      (vol g x.1:ℂ)^(-b) * (L g (exchange x).1:ℂ)^(-a))
  have hs : Summable term := by
    refine flag_weight_summable g ha hb (M := 1 + ‖(p:ℂ)^(-2*a)‖) ?_ _
    intro x
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans ?_
    unfold Elliptic.closedCell
    split
    · rw [norm_one]
      exact le_add_of_nonneg_right (norm_nonneg _)
    exact le_add_of_nonneg_left zero_le_one
  have hv := summable_base g w hw (s := b+a/2) (by
    change 3/2 < (b+a/2).re
    rw [add_re,div_ofNat_re]
    linarith)
  have hn : a*(1-a) ≠ 0 := mul_ne_zero
    (ne_zero_of_one_lt_re (by linarith)) (sub_ne_zero.mpr (by intro h; simp [← h] at ha))
  refine hs.hasSum_iff.mpr ?_
  rw [hs.tsum_prod,eq_div_iff hn,planeD,regularD,outer,base]
  have he := (hs.prod.mul_right (a*(1-a))).tsum_add (hv.mul_left ((p:ℂ)^(-a)))
  rw [tsum_mul_right,tsum_mul_left] at he
  have he' : (∑' v, ((∑' t, term (v,t)) * (a*(1-a)) +
      (p:ℂ)^(-a) * baseTerm g w (b+a/2) v)) =
      (p:ℂ)^(-a) * (a*(1-a)) * ∑' v, baseTerm g w (b+a/2) v *
        (Elliptic.thetaPair (Elliptic.dilate p ((γ v)⁻¹ • shape g (liftFrame v)))).Λ₀ a := by
    rw [← tsum_mul_left]
    refine tsum_congr fun v => ?_
    unfold term
    rw [plane_inner p g w γ ha b v]
    exact polar_eq ha _ _ _
  have H := he.symm.trans he'
  unfold baseTerm at H ⊢
  linear_combination H

end RamifiedSiegelSeries.Spherical.Flag

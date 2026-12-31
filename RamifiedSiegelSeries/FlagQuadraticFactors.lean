module

public import RamifiedSiegelSeries.FlagTwinExtension
public import RamifiedSiegelSeries.FlagArithmeticDefs

/-! # The completed quadratic factors and the two plane combinations -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex DirichletCharacter Elliptic Local Local.PadicModel

variable (p : ℕ) [Fact p.Prime]

theorem pn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)

def q (u : ℂ) := (p:ℂ)^u

theorem q_ne (u : ℂ) : q p u ≠ 0 := cpow_ne_zero_iff.mpr (.inl (pn p))

theorem q_add (u v : ℂ) : q p (u+v) = q p u * q p v := cpow_add _ _ (pn p)

theorem q_diff : Differentiable ℂ (q p) :=
  differentiable_id.const_cpow (.inl (pn p))

omit [Fact p.Prime] in
theorem q_one : q p 1 = p := cpow_one _

omit [Fact p.Prime] in
theorem q_neg (u : ℂ) : q p (-u) = (q p u)⁻¹ := cpow_neg _ _

theorem q_half : q p (1/2) ^ 2 = p := by
  rw [sq,← q_add,show (1:ℂ)/2+1/2 = 1 by norm_num,q_one]

def W (u : ℂ) := completedLFunction (legendreChar p) (1+2*u)

theorem W_diff (h2 : p ≠ 2) : Differentiable ℂ (W p) :=
  (differentiable_completedLFunction (legendreChar_ne_one p h2)).comp
    ((differentiable_id.const_mul (2:ℂ)).const_add 1)

theorem even_legendre {ω : ℚ_[p] → ℂ} (hω : TameQuadratic (p:ℤ_[p]) ω)
    (he : ω (-1) = 1) : Even (legendreChar p) := by
  change Elliptic.legendre p (-1) = 1
  have h := Hasse.legendre_eq hω (x := -1) isUnit_one.neg
  simpa [Hasse.legendre,Elliptic.legendre,he] using h

theorem W_eq (he : Even (legendreChar p)) {b : ℂ} (hb : 1 < b.re) :
    W p (b-1/2) = factor p b * arch b := by
  have hn : 2*b ≠ 0 := ne_zero_of_one_lt_re (by rw [two_mul,add_re]; linarith)
  have hg : arch b ≠ 0 :=
    right_ne_zero_of_mul (show riemannZeta (2*b) * arch b ≠ 0 from zetaFactor_ne hb)
  rw [W,show 1+2*(b-1/2)=2*b by ring,factor,LFunction_eq_completed_div_gammaFactor _ _ (.inl hn),
    he.gammaFactor_def,Gammaℝ,show -(2*b)/2 = -b by ring,show 2*b/2 = b by ring]
  exact (div_mul_cancel₀ _ hg).symm

theorem W_ne (he : Even (legendreChar p)) {u : ℂ} (hu : 1/2 < u.re) : W p u ≠ 0 := by
  have hb : 1 < (u+1/2).re := by norm_num; linarith
  have h := W_eq p he hb
  rw [add_sub_cancel_right] at h
  rw [h]
  exact mul_ne_zero (factor_ne_zero p hb)
    (right_ne_zero_of_mul (show riemannZeta _ * arch _ ≠ 0 from zetaFactor_ne hb))

/-- Plus and minus components in the two cells over the middle cusp. -/
def coeff (m : Bool) : ℂ := if m then -(p:ℂ) else 1

def scale (m : Bool) (u : ℂ) :=
  if m then q p (-u) - p * q p u else 1

theorem scale_diff (m : Bool) : Differentiable ℂ (scale p m) := by
  have h := q_diff p
  unfold scale
  cases m <;> simp
  fun_prop

/-- A symmetric combination of the complete plane sum and the sublattice
of index p. Neither this expression nor its continuation divides by a
difference of Satake parameters. -/
def middle (m : Bool) (u P D : ℂ) :=
  if m then q p (1/2)*(1+p)*D - p*(q p u + q p (-u))*P else P

omit [Fact p.Prime] in
theorem middle_neg (m : Bool) (u P D : ℂ) :
    middle p m (-u) P D = middle p m u P D := by
  simp [middle,add_comm]

theorem middle_eq (m : Bool) (u h k : ℂ) :
    middle p m u (h+k) (q p (-(u+1/2))*h + q p (u+1/2)*k) =
      scale p m u * (h+coeff p m*k) := by
  cases m
  · simp [middle,coeff,scale]
  simp only [middle,coeff,scale,ite_true,q_neg,q_add]
  have h₀ := q_ne p u
  have h₁ := q_ne p (1/2)
  field_simp
  linear_combination ((1+p)*q p u^2*k) * q_half p

def normal (s : ℂ) := q p (2*s-3/2) * W p (s-1) * W p (s-1/2) * Z (2*s-3/2)

theorem normal_diff (h2 : p ≠ 2) : Differentiable ℂ (normal p) := by
  have h := W_diff p h2
  have hq := q_diff p
  have hz := Z_diff
  unfold normal
  fun_prop

theorem normal_ne (he : Even (legendreChar p)) {s : ℂ} (hs : s ∈ domain₂) :
    normal p s ≠ 0 := by
  change 3/2 < s.re at hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (q_ne p _) (W_ne p he (by norm_num; linarith)))
    (W_ne p he (by norm_num; linarith))) (Z_ne (by rw [two_mul]; norm_num; linarith))

end RamifiedSiegelSeries.Spherical.QuadraticTwo

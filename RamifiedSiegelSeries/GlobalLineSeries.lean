module

public import RamifiedSiegelSeries.GlobalFlagsExchange
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import RamifiedSiegelSeries.GlobalLineHeight
public import RamifiedSiegelSeries.GlobalFlagSeries

/-! # Exchange the two flag coordinates before regularizing -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex

def zetaFactor (a : ℂ) := riemannZeta (2*a) * arch a

theorem zetaFactor_ne {a : ℂ} (ha : 1 < a.re) : zetaFactor a ≠ 0 := by
  have h : 1 < (2*a).re := by rw [two_mul,add_re]; linarith
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re h)
    (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_pos.ne')))
      (Gamma_ne_zero_of_re_pos (by linarith)))

variable (g : Sp 2 ℝ)
def L (l : Line) := lengthSq g l.val
def lineTerm (s b : ℂ) (l : Line) :=
  (L g l:ℂ)^(-s) * Elliptic.completed (lineShape g (frame l)) b

theorem L_pos (l : Line) : 0 < L g l := length_pos g l

theorem line_summable {m : ℝ} (hm : 2 < m) :
    Summable (fun l => L g l ^ (-m)) :=
  (summable_lengths g (m := m) (by simpa using hm)).subtype _

theorem line_summable_cpow {s : ℂ} (hs : 2 < s.re) :
    Summable (fun l => (L g l:ℂ)^(-s)) := by
  refine Summable.of_norm_bounded (line_summable g hs) fun l => ?_
  rw [norm_cpow_eq_rpow_re_of_pos (L_pos g l),neg_re]

theorem term_exchange (a b : ℂ) (v : Plane) (u : Prim) (l : Line) (t : Prim)
    (h₁ : l.val = embed (liftFrame v) u.val) (h₂ : v.val = side (frame l) t.val) :
    zetaFactor b * (riemannZeta (2*a) * (arch a * flagTerm g 1 a b (v,u.val))) =
      zetaFactor a * ((L g l:ℂ)^(-(a+b)) * (riemannZeta (2*b) *
        Elliptic.term (lineShape g (frame l)) b t.val)) := by
  have hv : vol g v = L g l * Elliptic.height (lineShape g (frame l)) t.val :=
    plane_line g h₂
  simp only [flagTerm,Pi.one_apply,one_mul,hv,← h₁,ofReal_mul,
    ofReal_mul_cpow (L_pos g l).le,neg_add,cpow_add _ _ (ofReal_ne_zero.mpr (L_pos g l).ne')]
  change _ * (_ * (_ * (_ * (L g l:ℂ)^(-a)))) = _
  rw [Elliptic.term,cpow_neg (Elliptic.height _ _:ℂ) b]
  unfold zetaFactor arch
  ring

variable {a b : ℂ}

theorem line_sum (ha : 2 < a.re) (hb : 3/2 < b.re)
    : HasSum (fun l => zetaFactor a * lineTerm g (a+b) b l)
      (zetaFactor b * (2 * completed g 1 (b+a/2) a)) := by
  have h : HasSum (fun x : Line × Prim =>
        zetaFactor a * ((L g x.1:ℂ)^(-(a+b)) * (riemannZeta (2*b) *
          Elliptic.term (lineShape g (frame x.1)) b x.2.val)))
      (zetaFactor b * (2 * completed g 1 (b+a/2) a)) := by
    apply exchange.hasSum_iff.mp
    apply ((primitive_sum g 1 (by simp) ha hb).mul_left (zetaFactor b)).congr_fun
    rintro ⟨v,u⟩
    exact (term_exchange g a b v u _ _ (exchange_line v u) (exchange_side v u)).symm
  refine h.prod_fiberwise fun l => (h.summable.prod_factor l).hasSum_iff.mpr ?_
  simp_rw [tsum_mul_left]
  rw [lineTerm,Elliptic.completed_primitive _ (by linarith)]
  simp [Elliptic.primitiveSum]

theorem line_total (ha : 2 < a.re) (hb : 3/2 < b.re) :
    Summable (lineTerm g (a+b) b) := by
  have hn := zetaFactor_ne (show 1 < a.re by linarith)
  exact ((line_sum g ha hb).summable.mul_left (zetaFactor a)⁻¹).congr (by
    intro l
    exact inv_mul_cancel_left₀ hn _)

end RamifiedSiegelSeries.Spherical.Flag

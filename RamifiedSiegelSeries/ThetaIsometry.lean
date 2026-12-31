module

public import RamifiedSiegelSeries.ThetaUnimodular

/-! # Gaussian sums, finite balls and full lattice isometries -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Finset Filter
open scoped Classical UpperHalfPlane Real Topology

variable {k : ℕ} (L : EvenUnimodular k)

def gauss (t : ℝ) (x : RationalSpace k) := Real.exp (-π*t*(rationalPair x x : ℝ))

def imag (t : ℝ) (ht : 0 < t) : ℍ := ⟨(t:ℂ)*Complex.I,by simpa using ht⟩

theorem term_imag {t : ℝ} (ht : 0 < t) (x : RationalSpace k) :
    term (imag t ht) x = gauss t x := by
  rw [term,gauss,Complex.ofReal_exp]
  congr 1
  change _ * ((t:ℂ)*Complex.I) = _
  push_cast
  linear_combination (π:ℂ)*t*(rationalPair x x:ℂ)*Complex.I_sq

theorem gauss_pos (t : ℝ) (x : RationalSpace k) : 0 < gauss t x :=
  Real.exp_pos _

theorem gauss_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun x : L.points => gauss t x.val) := by
  have h := (L.hasSum (imag t ht)).summable.norm
  simpa only [term_imag ht,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (gauss_pos t _)] using h

theorem gauss_sum {t : ℝ} (ht : 0 < t) :
    (∑' x : L.points, gauss t x.val) = (L.theta (imag t ht)).re := by
  unfold theta
  simp only [term_imag ht,← Complex.ofReal_tsum,Complex.ofReal_re]

def ball (B : ℚ) := {x : L.points | rationalPair x.val x.val ≤ B}

theorem finite_ball (B : ℚ) : (L.ball B).Finite := by
  have he : ∀ᶠ x : L.points in cofinite, gauss 1 x.val < Real.exp (-π*(B:ℝ)) :=
    (L.gauss_summable one_pos).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (Real.exp_pos _))
  apply (show {x : L.points | ¬ gauss 1 x.val < Real.exp (-π*(B:ℝ))}.Finite from he).subset
  intro x hx
  exact not_lt.mpr (Real.exp_le_exp.mpr (by
    rw [mul_one]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
    exact_mod_cast (show rationalPair x.val x.val ≤ B from hx)))

def frame (i : Fin (2*k)) : L.points := ⟨L.denom • axis i,L.axis_mem i⟩

theorem pair_frame (v : L.points) (i : Fin (2*k)) :
    rationalPair (L.frame i).val v.val = L.denom * v.val i := by
  simp [frame,rationalPair,axis,Pi.single_apply,mul_ite,ite_mul]

theorem pair_ext (v w : L.points)
    (h : ∀ i, rationalPair (L.frame i).val v.val = rationalPair (L.frame i).val w.val) :
    v = w := by
  exact Subtype.ext (funext fun i => mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (NeZero.ne L.denom) : (L.denom:ℚ) ≠ 0)
    (by simpa only [pair_frame] using h i))

def aut : Subgroup (Equiv.Perm L.points) where
  carrier := {g | ∀ u v, rationalPair (g u).val (g v).val = rationalPair u.val v.val}
  mul_mem' := by
    intro g h hg hh u v
    exact (hg _ _).trans (hh u v)
  one_mem' := fun _ _ => rfl
  inv_mem' := by
    intro g hg u v
    simpa using (hg (g.symm u) (g.symm v)).symm

def frameImage (g : L.aut) (i : Fin (2*k)) :
    L.ball (rationalPair (L.frame i).val (L.frame i).val) :=
  ⟨g.val (L.frame i),(g.property _ _).le⟩

theorem frameImage_injective : Function.Injective L.frameImage := by
  intro f g h
  have he (i) : f.val (L.frame i) = g.val (L.frame i) := congrArg Subtype.val (congrFun h i)
  apply Subtype.ext
  apply Equiv.ext
  intro v
  obtain ⟨w,hw⟩ := g.val.surjective (f.val v)
  have hv : v = w := by
    apply L.pair_ext
    intro i
    exact (f.property (L.frame i) v).symm.trans
      (by rw [he,← hw]; exact g.property _ _)
  rw [hv,hw,hv]

instance fintype_aut : Fintype L.aut := by
  letI (B : ℚ) := (L.finite_ball B).fintype
  exact Fintype.ofInjective L.frameImage L.frameImage_injective

def isometric (D : EvenUnimodular k) := ∃ g : L.points ≃ D.points,
  ∀ u v, rationalPair (g u).val (g v).val = rationalPair u.val v.val

theorem isometric_theta {D : EvenUnimodular k} (h : L.isometric D) (z : ℍ) :
    L.theta z = D.theta z := by
  obtain ⟨g,hg⟩ := h
  rw [theta,theta,← g.tsum_eq (fun v => term z v.val)]
  simp only [term,hg]

theorem average_aut {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → EvenUnimodular k)
    (hk : k = 4 ∨ k = 8) (z : ℍ) :
    genusTheta (autWeight fun i => (D i).aut) (fun i => (D i).theta) z =
      ModularForm.E (by omega : 3 ≤ k) z :=
  average_eq_E D _ (mass_ne_zero (fun i => (D i).aut)) hk z

end RamifiedSiegelSeries.Elliptic.EvenUnimodular

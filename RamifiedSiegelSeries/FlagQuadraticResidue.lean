module

public import RamifiedSiegelSeries.FlagQuadraticWeyl
public import RamifiedSiegelSeries.FlagArithmetic

/-!
# Three entire completions of the actual quadratic Siegel coset sums

We restrict both pairs to the Levi residue line. The complementary member
of the minus pair is not needed. The other three restrictions have no
denominators and are symmetric at every complex argument.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

theorem coordinates (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω) (he : ω (-1) = 1) :
    Coordinates p ω :=
  ⟨h2,hω,he,side_split h2 hω he,plane_split h2 hω⟩

def delta (p : ℕ) (s : ℂ) := scale p true (2*s-3/2)

theorem delta_diff (p : ℕ) [Fact p.Prime] : Differentiable ℂ (delta p) :=
  (scale_diff p true).comp ((differentiable_id.const_mul _).sub_const _)

theorem delta_ne (p : ℕ) [Fact p.Prime] {s : ℂ} (hs : s ∈ domain₂) : delta p s ≠ 0 := by
  change 3/2 < s.re at hs
  let t := 2*s-3/2
  have ht : 0 < t.re := by unfold t; rw [two_mul]; norm_num; linarith
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h (z : ℂ) : ‖q p z‖ = (p:ℝ)^z.re := by
    rw [q,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by linarith)]
  change q p (-t) - p * q p t ≠ 0
  apply sub_ne_zero.mpr
  intro he
  have hn := congrArg norm he
  rw [h,norm_mul,h,norm_natCast,neg_re] at hn
  have h₁ := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos ht)
  have h₂ := Real.one_lt_rpow hp ht
  linarith [one_lt_mul_of_lt_of_le hp h₂.le]

namespace Coordinates
variable (C : Coordinates p ω) (g : Sp 2 ℝ)

def residue (m i : Bool) (s : ℂ) := -4 * (C.pair g m).F i (s-1/2) (s-1)
def mid (s : ℂ) := C.residue g false false s / gaussFactor p
def plus := C.residue g false true
def minus := C.residue g true true

theorem residue_diff (m i : Bool) : Differentiable ℂ (C.residue g m i) :=
  ((C.pair g m).diff i _ _ (differentiable_id.sub_const (1/2))
    (differentiable_id.sub_const 1)).const_mul _

theorem residue_reflect (m i : Bool) (s : ℂ) :
    C.residue g m i (3/2-s) = C.residue g m i s := by
  rw [residue,residue,show 3/2-s-1/2 = -(s-1) by ring,
    show 3/2-s-1 = -(s-1/2) by ring,Twin.reflect]

theorem mid_diff : Differentiable ℂ (C.mid g) :=
  (C.residue_diff g false false).div_const _

theorem mid_reflect (s : ℂ) : C.mid g (3/2-s) = C.mid g s := by
  rw [mid,mid,residue_reflect]

private theorem at_one (m i : Bool) {s : ℂ} (hs : 5/2 < s.re) :
    C.residue g m i s = normal p s *
      (if i then scale p m (2*s-3/2) * (levelSeries p ω 2 g s +
        p * coeff p m * levelSeries p ω 0 g s)
       else -(gaussFactor p * middle p m (1/2) (-levelSeries p ω 1 g s)
          (C.D g s 1))) := by
  have h : planeRegion (s-1/2) (s-1) := by
    unfold planeRegion
    norm_num
    exact ⟨by linarith,by linarith,by linarith⟩
  rw [residue,Twin.F_plane _ _ h]
  change -4 * C.P g m i (s-1/2) (s-1) = _
  simp only [P,show s-1/2-(s-1) = 1/2 by ring,show s-1/2+(s-1) = 2*s-3/2 by ring,
    show (2*s-3/2)/2+3/4 = s by ring,show (1:ℂ)/2+1/2 = 1 by norm_num,
    cleared,sub_self,mul_zero,zero_mul,zero_sub,prime_base (.inl C.tame),normal]
  split <;> ring

private theorem extend_eq {f h : ℂ → ℂ} (df : Differentiable ℂ f)
    (dh : DifferentiableOn ℂ h domain₂) (he : ∀ s : ℂ, 5/2 < s.re → f s = h s)
    {s : ℂ} (hs : s ∈ domain₂) : f s = h s := by
  have ho : IsOpen domain₂ := isOpen_lt continuous_const continuous_re
  exact right_unique (fun z _ => df z) (fun z hz => dh.differentiableAt (ho.mem_nhds hz))
    (fun _ _ hz => he _ (by linarith)) s hs

theorem mid_eq {s : ℂ} (hs : s ∈ domain₂) :
    C.mid g s = normal p s * levelSeries p ω 1 g s := by
  refine extend_eq (C.mid_diff g) ((normal_diff p C.h2).differentiableOn.mul
    (levelSeries_diff_two 1 g p C.tame)) ?_ hs
  intro z hz
  rw [mid,C.at_one g false false hz]
  simp only [Bool.false_eq_true,ite_false,middle,mul_neg,neg_neg]
  field_simp [gaussFactor_ne_zero p C.h2]
  rfl

theorem mix_eq (m : Bool) {s : ℂ} (hs : s ∈ domain₂) :
    C.residue g m true s = normal p s * (scale p m (2*s-3/2) *
      (levelSeries p ω 2 g s + p * coeff p m * levelSeries p ω 0 g s)) := by
  have d := (scale_diff p m).comp
    (show Differentiable ℂ (fun s : ℂ => 2*s-3/2) by fun_prop)
  exact extend_eq (C.residue_diff g m true) ((normal_diff p C.h2).differentiableOn.mul
    (d.differentiableOn.mul ((levelSeries_diff_two 2 g p C.tame).add
      ((levelSeries_diff_two 0 g p C.tame).const_mul _)))) (fun _ h => C.at_one g m true h) hs

theorem plus_eq {s : ℂ} (hs : s ∈ domain₂) :
    C.plus g s = normal p s * (levelSeries p ω 2 g s + p * levelSeries p ω 0 g s) := by
  simpa [plus,scale,coeff] using C.mix_eq g false hs

theorem minus_eq {s : ℂ} (hs : s ∈ domain₂) :
    C.minus g s = normal p s * (delta p s * (levelSeries p ω 2 g s -
      (p:ℂ)^2 * levelSeries p ω 0 g s)) := by
  rw [minus,C.mix_eq g true hs]
  simp only [coeff,ite_true,delta]
  ring

end Coordinates

end RamifiedSiegelSeries.Spherical.QuadraticTwo

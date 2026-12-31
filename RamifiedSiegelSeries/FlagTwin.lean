module

public import RamifiedSiegelSeries.GlobalSiegelTwo

/-! # Gluing pairs of flag sums interchanged by the long simple reflection

The short simple reflection fixes each member separately. Negating either
coordinate exchanges the two members. Thus the negative transposition
preserves both, with no division on the reflection hyperplanes.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Filter Topology

structure Twin where
  P : Bool → ℂ → ℂ → ℂ
  L : Bool → ℂ → ℂ → ℂ
  swap : ∀ i x y, P i x y = P i y x
  flip : ∀ i x y, L i x (-y) = L (!i) x y
  overlap : ∀ i {x y : ℂ}, 3/2 < x.re-y.re → 1 < y.re → P i x y = L i x y
  plane : ∀ i {x y}, planeRegion x y → Good (P i) x y
  line : ∀ i {x y}, lineRegion x y → Good (L i) x y

namespace Twin
variable (T : Twin) (i : Bool)

def sign (x : ℂ) (i : Bool) := if 0 < x.re then i else !i

theorem sign_not (x : ℂ) : sign x (!i) = !(sign x i) := by unfold sign; split <;> rfl

theorem sign_comm (x y : ℂ) : sign x (sign y i) = sign y (sign x i) := by
  unfold sign
  split_ifs <;> simp

def outside (x y : ℂ) : ℂ :=
  if 1 < |x.re| then
    if 1 < |y.re| then T.P (sign y (sign x i)) (fold x) (fold y)
    else T.L (sign x i) (fold x) y
  else if 1 < |y.re| then T.L (sign y i) (fold y) x else 0

theorem outside_swap (x y : ℂ) : T.outside i x y = T.outside i y x := by
  unfold outside
  split_ifs <;> first | rfl | rw [sign_comm,T.swap]

theorem outside_neg (x y : ℂ) : T.outside i (-x) y = T.outside (!i) x y := by
  simp only [outside,neg_re,abs_neg]
  by_cases hx : 1 < |x.re|
  · have he : fold (-x) = fold x ∧ sign (-x) i = sign x (!i) := by
      unfold fold sign
      rw [neg_re]
      rcases lt_abs.mp hx with h|h
      · simp [show ¬ 0 < -x.re by linarith,show 0 < x.re by linarith]
      · simp [show 0 < -x.re by linarith,show ¬ 0 < x.re by linarith]
    simp only [he.1,he.2,hx,ite_true]
  simp only [hx,ite_false,T.flip,sign_not]

theorem outside_plane {x y : ℂ} (hx : 1 < x.re) (hy : 1 < y.re) :
    T.outside i x y = T.P i x y := by
  simp [outside,fold,sign,abs_of_pos (by linarith : 0 < x.re),abs_of_pos (by linarith : 0 < y.re),
    hx,hy,show 0 < x.re by linarith,show 0 < y.re by linarith]

theorem outside_line {x y : ℂ} (hx : 5 < x.re) (hy : |y.re| < 3) :
    T.outside i x y = T.L i x y := by
  have hp : 0 < x.re := by linarith
  have he : fold x = x := ite_eq_left hp
  have hi : sign x i = i := ite_eq_left hp
  simp only [outside,abs_of_pos hp,show 1 < x.re by linarith,he,hi,ite_true]
  split
  next h =>
    rw [T.overlap _ (by rw [fold_re]; linarith) (by rw [fold_re]; exact h)]
    unfold fold sign
    split <;> simp [T.flip]
  rfl

variable {x y : ℂ}

theorem good_swap (h : Good (T.outside i) y x) : Good (T.outside i) x y := by
  refine (h.transform x y Prod.snd Prod.fst continuous_snd continuous_fst
    (fun _ _ _ hv => hv) (fun _ _ hu _ => hu) rfl rfl).congr ?_
  exact Eventually.of_forall fun _ => T.outside_swap _ _ _

theorem good_neg (h : Good (T.outside (!i)) (-x) y) : Good (T.outside i) x y := by
  refine (h.transform x y (fun p => -p.1) Prod.snd continuous_fst.neg continuous_snd
    (fun _ _ hu _ => hu.neg) (fun _ _ _ hv => hv) rfl rfl).congr ?_
  exact Eventually.of_forall fun _ => by rw [T.outside_neg,Bool.not_not]

theorem good_positive (hx : 10 < x.re) (hy : 1 < y.re) : Good (T.outside i) x y := by
  have hx' : 1 < x.re := by linarith
  refine (T.plane i ⟨hx',hy,by linarith⟩).congr ?_
  have h₁ : ContinuousAt (fun p : ℂ × ℂ => p.1.re) (x,y) := by fun_prop
  have h₂ : ContinuousAt (fun p : ℂ × ℂ => p.2.re) (x,y) := by fun_prop
  filter_upwards [h₁.eventually (lt_mem_nhds hx'),h₂.eventually (lt_mem_nhds hy)] with p hp hq
  exact (T.outside_plane i hp hq).symm

theorem good_axis (hx : 10 < x.re) (hy : |y.re| < 3) : Good (T.outside i) x y := by
  have hx' : 5 < x.re := by linarith
  obtain ⟨hm,hp⟩ := abs_lt.mp hy
  refine (T.line i (x := x) (y := y) ⟨by linarith,by linarith,by linarith⟩).congr ?_
  have h₁ : ContinuousAt (fun p : ℂ × ℂ => p.1.re) (x,y) := by fun_prop
  have h₂ : ContinuousAt (fun p : ℂ × ℂ => |p.2.re|) (x,y) := by fun_prop
  filter_upwards [h₁.eventually (lt_mem_nhds hx'),h₂.eventually (gt_mem_nhds hy)] with p hp hq
  exact (T.outside_line i hp hq).symm

theorem good_right (hx : 10 < x.re) : Good (T.outside i) x y := by
  by_cases h : |y.re| < 3
  · exact T.good_axis i hx h
  rcases lt_abs.mp (show 1 < |y.re| by linarith) with h|h
  · exact T.good_positive i hx h
  apply good_swap
  apply good_neg
  apply good_swap
  exact T.good_positive (!i) hx (by rwa [neg_re])

theorem good_vertical (hx : 10 < |x.re|) : Good (T.outside i) x y := by
  rcases lt_abs.mp hx with h|h
  · exact T.good_right i h
  exact T.good_neg i (T.good_right (!i) (by rwa [neg_re]))

theorem outside_good (x y : ℂ) (h : 10 < |x.re| ∨ 10 < |y.re|) :
    Good (T.outside i) x y := by
  rcases h with h|h
  · exact T.good_vertical i h
  exact T.good_swap i (T.good_vertical i h)

end Twin
end RamifiedSiegelSeries.Spherical.Flag

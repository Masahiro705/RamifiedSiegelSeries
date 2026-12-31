module

public import RamifiedSiegelSeries.GlobalFlagWeyl

/-! # Weyl gluing outside a bounded box of real parts -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Filter Topology
variable (g : Sp 2 ℝ)

def fold (x : ℂ) := if 0 < x.re then x else -x

def exterior (x y : ℂ) : ℂ :=
  if 1 < |x.re| then
    if 1 < |y.re| then planeChart g (fold x) (fold y)
    else lineChart g (fold x) y
  else if 1 < |y.re| then lineChart g (fold y) x else 0

theorem exterior_swap (x y : ℂ) : exterior g x y = exterior g y x := by
  unfold exterior
  split_ifs <;> first | rfl | exact plane_symm _ _ _

theorem fold_re (x : ℂ) : (fold x).re = |x.re| := by
  unfold fold
  split
  next h => exact (abs_of_pos h).symm
  next h => rw [neg_re,abs_of_nonpos (not_lt.mp h)]

theorem exterior_neg (x y : ℂ) : exterior g (-x) y = exterior g x y := by
  simp only [exterior,neg_re,abs_neg]
  by_cases hx : 1 < |x.re|
  · have he : fold (-x) = fold x := by
      unfold fold
      rw [neg_re]
      rcases lt_abs.mp hx with h|h
      · rw [ite_eq_right (by linarith : ¬ 0 < -x.re),ite_eq_left (by linarith : 0 < x.re),neg_neg]
      · rw [ite_eq_left (by linarith : 0 < -x.re),ite_eq_right (by linarith : ¬ 0 < x.re)]
    simp only [he,hx,ite_true]
  simp only [hx,ite_false,line_symm]

theorem exterior_neg_right (x y : ℂ) : exterior g x (-y) = exterior g x y := by
  rw [exterior_swap,exterior_neg,exterior_swap]

theorem exterior_plane {x y : ℂ} (hx : 1 < x.re) (hy : 1 < y.re) :
    exterior g x y = planeChart g x y := by
  simp [exterior,fold,abs_of_pos (by linarith : 0 < x.re),abs_of_pos (by linarith : 0 < y.re),
    hx,hy,show 0 < x.re by linarith,show 0 < y.re by linarith]

theorem exterior_line {x y : ℂ} (hx : 5 < x.re) (hy : |y.re| < 3) :
    exterior g x y = lineChart g x y := by
  have hp : 0 < x.re := by linarith
  have he : fold x = x := ite_eq_left hp
  simp only [exterior,abs_of_pos hp,show 1 < x.re by linarith,he,ite_true]
  split
  next h =>
    rw [chart_overlap g (by rw [fold_re]; linarith) (by rw [fold_re]; exact h)]
    unfold fold
    split <;> first | rfl | exact line_symm g _ _
  rfl

/-- Joint continuity, with complex differentiability along every entire curve. -/
def Good (f : ℂ → ℂ → ℂ) (x y : ℂ) : Prop :=
  ContinuousAt (fun p : ℂ × ℂ => f p.1 p.2) (x,y) ∧
    ∀ (u v : ℂ → ℂ), Differentiable ℂ u → Differentiable ℂ v →
      ∀ t, u t = x → v t = y → DifferentiableAt ℂ (fun z => f (u z) (v z)) t

variable {f f' : ℂ → ℂ → ℂ} {x y : ℂ}

theorem Good.congr (h : Good f x y)
    (he : ∀ᶠ p : ℂ × ℂ in 𝓝 (x,y), f p.1 p.2 = f' p.1 p.2) : Good f' x y := by
  refine ⟨h.1.congr he,fun u v hu hv t ht ht' => ?_⟩
  have hc : Tendsto (fun z => (u z,v z)) (𝓝 t) (𝓝 (x,y)) := by
    rw [← ht,← ht']
    exact ((hu t).continuousAt.prodMk (hv t).continuousAt).tendsto
  exact (h.2 u v hu hv t ht ht').congr_of_eventuallyEq ((hc.eventually he).mono
    (fun _ h' => h'.symm))

theorem Good.transform (h : Good f x y) (a b : ℂ) (r s : ℂ × ℂ → ℂ)
    (hr : Continuous r) (hs : Continuous s)
    (dr : ∀ u v : ℂ → ℂ, Differentiable ℂ u → Differentiable ℂ v →
      Differentiable ℂ (fun t => r (u t,v t)))
    (ds : ∀ u v : ℂ → ℂ, Differentiable ℂ u → Differentiable ℂ v →
      Differentiable ℂ (fun t => s (u t,v t)))
    (ha : r (a,b) = x) (hb : s (a,b) = y) :
    Good (fun u v => f (r (u,v)) (s (u,v))) a b := by
  subst x y
  refine ⟨h.1.tendsto.comp ((hr.prodMk hs).continuousAt (x := (a,b))).tendsto,?_⟩
  rintro u v hu hv t rfl rfl
  exact h.2 _ _ (dr _ _ hu hv) (ds _ _ hu hv) t rfl rfl

theorem good_swap (h : Good (exterior g) y x) : Good (exterior g) x y := by
  refine (h.transform x y Prod.snd Prod.fst continuous_snd continuous_fst
    (fun _ _ _ hv => hv) (fun _ _ hu _ => hu) rfl rfl).congr ?_
  exact Eventually.of_forall fun _ => exterior_swap _ _ _

theorem good_neg (h : Good (exterior g) (-x) y) : Good (exterior g) x y := by
  refine (h.transform x y (fun p => -p.1) Prod.snd continuous_fst.neg continuous_snd
    (fun _ _ hu _ => hu.neg) (fun _ _ _ hv => hv) rfl rfl).congr ?_
  exact Eventually.of_forall fun _ => exterior_neg _ _ _

end RamifiedSiegelSeries.Spherical.Flag

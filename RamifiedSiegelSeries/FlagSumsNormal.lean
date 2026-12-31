module

public import RamifiedSiegelSeries.FlagSumsDefs

/-! # Normal convergence with an arbitrary bounded flag weight -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex
open scoped UpperHalfPlane

private def box (m l r : ℝ) :=
  {p : ℂ × ℂ | (1-m < p.2.re ∧ p.2.re < m) ∧ l < p.1.re ∧ p.1.re < r}

private theorem box_open (m l r : ℝ) : IsOpen (box m l r) := by
  have ca := continuous_re.comp (continuous_snd (X := ℂ))
  have cs := continuous_re.comp (continuous_fst (Y := ℂ))
  exact ((isOpen_lt continuous_const ca).inter (isOpen_lt ca continuous_const)).inter
    ((isOpen_lt continuous_const cs).inter (isOpen_lt cs continuous_const))

private theorem bound_between {s l r x : ℝ} (hx : 0 < x) (hl : l < s) (hr : s < r) :
    x ^ (-s) ≤ x ^ (-l) + x ^ (-r) := by
  rcases le_total 1 x with h|h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hl.le))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge hx h (neg_le_neg hr.le))

theorem good_outer {ι : Type} {H : ι → ℝ} {w : ι → ℂ} {F : ι → ℂ → ℂ}
    (hH : ∀ i, 0 < H i) (hw : ∀ i, ‖w i‖ ≤ 1) (hd : ∀ i, Differentiable ℂ (F i))
    {s a : ℂ} {m d : ℝ} (hl : 1-m < a.re) (hr : a.re < m) (hs : d < s.re)
    {M : ι → ℝ} (hM : ∀ r : ℝ, d < r → Summable (fun i => H i ^ (-r) * M i))
    (hF : ∀ i z, 1-m ≤ z.re → z.re ≤ m → ‖F i z‖ ≤ M i) :
    Good (outer H w F) s a := by
  obtain ⟨l,hl',hx⟩ := exists_between hs
  obtain ⟨r,hx'⟩ := exists_gt s.re
  have hu := (hM l hl').add (hM r (hs.trans hx'))
  let term := fun i (p : ℂ × ℂ) => w i * (H i:ℂ)^(-p.1) * F i p.2
  have ht (i) (p : ℂ × ℂ) (hp : p ∈ box m l r) :
      ‖term i p‖ ≤ H i ^ (-l) * M i + H i ^ (-r) * M i := by
    have hf := hF i p.2 hp.1.1.le hp.1.2.le
    unfold term
    rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos (hH i),neg_re,← add_mul]
    exact mul_le_mul ((mul_le_of_le_one_left
      (Real.rpow_nonneg (hH i).le _) (hw i)).trans (bound_between (hH i) hp.2.1 hp.2.2))
      hf (norm_nonneg _) (by have := hH i; positivity)
  constructor
  · have h : ContinuousOn (fun p => ∑' i, term i p) (box m l r) := by
      refine continuousOn_tsum (f := term) ?_ hu ht
      intro i
      have hn := ofReal_ne_zero.mpr (hH i).ne'
      exact ((continuous_const.mul (continuous_fst.neg.const_cpow (.inl hn))).mul
        ((hd i).continuous.comp continuous_snd)).continuousOn
    exact (h.continuousAt ((box_open m l r).mem_nhds ⟨⟨hl,hr⟩,hx,hx'⟩)).div_const _
  · rintro u v du dv t rfl rfl
    let q := fun z => (u z,v z)
    have ho := (box_open m l r).preimage
      (show Continuous q from du.continuous.prodMk dv.continuous)
    have D : DifferentiableOn ℂ (fun z => ∑' i, term i (q z)) (q ⁻¹' box m l r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (F := fun i z => term i (q z)) hu ?_ ho (fun i z hz => ht i _ hz)
      intro i
      have hn := ofReal_ne_zero.mpr (hH i).ne'
      exact (((differentiable_const (w i)).mul (du.neg.const_cpow (.inl hn))).mul
        ((hd i).comp dv)).differentiableOn
    exact (D.differentiableAt (ho.mem_nhds (x := t) ⟨⟨hl,hr⟩,hx,hx'⟩)).div_const _

variable (g : Sp 2 ℝ)

theorem plane_endpoint {m : ℝ} (hm : 2 < m) (C : ℝ) (r : ℝ) (hr : 3/2+m/2 < r) :
    Summable (fun v => vol g v ^ (-r) *
      (C * (‖(Elliptic.thetaPair (shape g (liftFrame v))).Λ₀ m‖ + 1))) := by
  have ht := (summable_part g 1 (by simp)
    (s := r) (a := m) (by
      obtain ⟨m',hl,h⟩ := exists_between (show m < 2*(r-3/2) by linarith)
      exact ⟨m',hm.trans hl,by rw [ofReal_re]; linarith,hl,by rw [ofReal_re]; linarith⟩)).norm
  have hu := vol_summable g (show 3/2 < r by linarith)
  refine ((ht.add hu).mul_left C).congr fun v => ?_
  rw [part,baseTerm,Pi.one_apply,one_mul,norm_mul,
    norm_cpow_eq_rpow_re_of_pos (vol_pos g v),neg_re,ofReal_re]
  ring

theorem line_endpoint {m : ℝ} (hm : 3/2 < m) (C : ℝ) (r : ℝ) (hr : 2+m < r) :
    Summable (fun l => L g l ^ (-r) *
      (C * (‖(Elliptic.thetaPair (lineShape g (frame l))).Λ₀ m‖ + 1))) := by
  have ht := (line_initial g (s := r) (b := m) hm hr).norm
  have hu := line_summable g (show 2 < r by linarith)
  refine ((ht.add hu).mul_left C).congr fun l => ?_
  rw [linePart,norm_mul,norm_cpow_eq_rpow_re_of_pos (L_pos g l),neg_re,ofReal_re]
  ring

end RamifiedSiegelSeries.Spherical.Flag

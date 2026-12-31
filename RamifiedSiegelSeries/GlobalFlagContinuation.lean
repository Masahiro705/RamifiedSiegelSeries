module

public import RamifiedSiegelSeries.GlobalFlagIntegral

/-! # The Levi reflection and both Siegel residues of the degree-two flag series -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Filter Topology
variable (g : Sp 2 ℝ) (w : Plane → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)

/-- The second coordinate is the line exponent. The first is the exponent
of the squared plane covolume after the binary lattice is made unimodular. -/
def completed (s a : ℂ) :=
  regular g w s a - base g w s / a - base g w s / (1-a)

def cleared (s a : ℂ) := a * (1-a) * regular g w s a - base g w s

theorem cleared_eq (s : ℂ) {a : ℂ} (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    cleared g w s a = a * (1-a) * completed g w s a := by
  have h := sub_ne_zero.mpr (Ne.symm h₁)
  unfold cleared completed
  field_simp
  ring

theorem completed_reflection (s a : ℂ) :
    completed g w s (1-a) = completed g w s a := by
  simp only [completed,regular_reflection,sub_sub_cancel]
  ring

theorem cleared_reflection (s a : ℂ) :
    cleared g w s (1-a) = cleared g w s a := by
  simp only [cleared,regular_reflection,sub_sub_cancel]
  ring

/-- In ordinary flag coordinates the affine reflection changes both exponents. -/
theorem levi_reflection (a b : ℂ) :
    completed g w ((b+a-1/2)+(1-a)/2) (1-a) = completed g w (b+a/2) a := by
  rw [show ((b+a-1/2)+(1-a)/2) = b+a/2 by ring,completed_reflection]

theorem tube_open {s a : ℂ → ℂ} (ds : Differentiable ℂ s) (da : Differentiable ℂ a) :
    IsOpen {x | tube (s x) (a x)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨m,hm,hl,hr,hs⟩
  have ca := (continuous_re.comp da.continuous).continuousAt (x := x)
  have cs := (continuous_re.comp ds.continuous).continuousAt (x := x)
  filter_upwards [ca.eventually (lt_mem_nhds hl),ca.eventually (gt_mem_nhds hr),
    cs.eventually (lt_mem_nhds hs)] with y h₁ h₂ h₃
  exact ⟨m,hm,h₁,h₂,h₃⟩

include hw
variable {s a : ℂ → ℂ} (ds : Differentiable ℂ s) (da : Differentiable ℂ a)
include ds da in
theorem completed_meromorphic :
    MeromorphicOn (fun y => completed g w (s y) (a y)) {x | tube (s x) (a x)} := by
  let U := {x | tube (s x) (a x)}
  have hU := tube_open ds da
  have dr : DifferentiableOn ℂ (fun y => regular g w (s y) (a y)) U :=
    fun _ hy => (regular_diff g w hw ds da hy).differentiableWithinAt
  have db : DifferentiableOn ℂ (fun y => base g w (s y)) U :=
    (base_diff g w hw).comp ds.differentiableOn (fun _ hy => tube_domain hy)
  intro x hx
  have hr := (dr.analyticAt (hU.mem_nhds hx)).meromorphicAt
  have hb := (db.analyticAt (hU.mem_nhds hx)).meromorphicAt
  have ha := (da.analyticAt x).meromorphicAt
  exact (hr.sub (hb.div ha)).sub (hb.div ((MeromorphicAt.const 1 x).sub ha))

include ds da in
theorem cleared_holomorphic :
    DifferentiableOn ℂ (fun y => cleared g w (s y) (a y)) {x | tube (s x) (a x)} := by
  intro x hx
  have hb := (base_diff g w hw).comp ds.differentiableOn
    (s := {x | tube (s x) (a x)}) (fun _ hy => tube_domain hy)
  exact (((da.mul ((differentiable_const _).sub da) x).mul
    (regular_diff g w hw ds da hx)).differentiableWithinAt).sub (hb _ hx)

variable {s : ℂ}

theorem residue_one (h : 5/2 < s.re) :
    Tendsto (fun a => (a-1) * completed g w s a) (𝓝[≠] 1) (𝓝 (base g w s)) := by
  have ht : tube s 1 := by
    obtain ⟨m,hm,hm'⟩ := exists_between (show 2 < 2*(s.re-3/2) by linarith)
    exact ⟨m,hm,by rw [one_re]; linarith,by rw [one_re]; linarith,by linarith⟩
  have hc := (cleared_holomorphic g w hw (differentiable_const s) differentiable_id)
    |>.continuousOn |>.continuousAt ((tube_open (differentiable_const s) differentiable_id).mem_nhds
      (x := (1:ℂ)) ht)
  have hf : Tendsto (fun a => -(cleared g w s a) / a) (𝓝[≠] 1) (𝓝 (base g w s)) := by
    have H : ContinuousAt (fun a => -(cleared g w s a) / a) 1 :=
      hc.neg.div continuousAt_id one_ne_zero
    simpa [cleared] using H.continuousWithinAt (s := ({1}ᶜ : Set ℂ)) |>.tendsto
  refine hf.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ne_fun
    continuous_id (continuous_const (y := (0:ℂ))) |>.mem_nhds (x := (1:ℂ)) one_ne_zero)]
    with a h₁ h₀
  change a ≠ 0 at h₀
  change a ≠ 1 at h₁
  rw [cleared_eq g w s h₀ h₁]
  field_simp
  ring

theorem residue_zero (h : 5/2 < s.re) :
    Tendsto (fun a => a * completed g w s a) (𝓝[≠] 0) (𝓝 (-base g w s)) := by
  have ht : Tendsto (fun a : ℂ => 1-a) (𝓝[≠] 0) (𝓝[≠] 1) := by
    rw [nhdsWithin,nhdsWithin]
    refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
    · change Tendsto (fun a : ℂ => 1-a) (𝓝[≠] 0) (𝓝 1)
      have H : ContinuousWithinAt (fun a : ℂ => 1-a) {0}ᶜ 0 := by fun_prop
      simpa only [sub_zero] using H.tendsto
    · change ∀ᶠ a : ℂ in 𝓝[≠] 0, 1 - a ∈ ({1}ᶜ : Set ℂ)
      filter_upwards [self_mem_nhdsWithin] with a ha
      simpa using ha
  simpa [Function.comp_def,completed_reflection] using ((residue_one g w hw h).comp ht).neg

end RamifiedSiegelSeries.Spherical.Flag

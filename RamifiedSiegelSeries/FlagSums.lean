module

public import RamifiedSiegelSeries.FlagSumsNormal
public import RamifiedSiegelSeries.FlagSumsPlane
public import RamifiedSiegelSeries.FlagBinaryStrip

/-! # Both ramified flag charts are analytic across their respective walls -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Matrix
open scoped UpperHalfPlane MatrixGroups

variable (p : ℕ) [Fact p.Prime] (g : Sp 2 ℝ)

section
variable (w : Line → ℂ) (γ : Line → SL(2,ℤ)) (hw : ∀ l, ‖w l‖ ≤ 1) (h2 : p ≠ 2)
    {s b : ℂ}

include hw h2

theorem good_lineA (h : lineTube s b) : Good (lineA p g w γ) s b := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  unfold lineA
  refine good_outer (L_pos g) hw (fun _ => (Elliptic.legendre_fourier p h2).cuspA_diff _)
    hl hr hs (line_endpoint g hm (Elliptic.stripConst p m)) ?_
  intro l z hl' hr'
  have h := Elliptic.cuspA_strip p ((γ l)⁻¹ • lineShape g (frame l)) h2
    (show 1 < m by linarith) hl' hr'
  rw [Elliptic.thetaPair_smul] at h
  exact h

theorem good_lineB (h : lineTube s b) : Good (lineB p g w γ) s b := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  change Good (outer (L g) w (fun l =>
    Elliptic.cuspB' p ((γ l)⁻¹ • lineShape g (frame l)))) s b
  refine good_outer (L_pos g) hw (fun _ => Elliptic.cuspB'_diff p _ h2)
    hl hr hs (line_endpoint g hm (Elliptic.stripConst p m)) ?_
  intro l z hl' hr'
  have h := Elliptic.cuspB'_strip p ((γ l)⁻¹ • lineShape g (frame l)) h2
    (show 1 < m by linarith) hl' hr'
  rw [Elliptic.thetaPair_smul] at h
  exact h

end

section
variable (w : Plane → ℂ) (γ : Plane → SL(2,ℤ)) (hw : ∀ v, ‖w v‖ ≤ 1) {s a : ℂ}

include hw

theorem good_regularD (h : tube s a) : Good (regularD p g w γ) s a := by
  obtain ⟨m,hm,hl,hr,hs⟩ := h
  unfold regularD
  refine good_outer (vol_pos g) hw (fun _ => Elliptic.completed_entire _)
    hl hr hs (plane_endpoint g hm (Elliptic.stripConst p m)) ?_
  intro v z hl' hr'
  have h := Elliptic.dilate_strip p ((γ v)⁻¹ • shape g (liftFrame v))
    (show 1 < m by linarith) hl' hr'
  rw [Elliptic.thetaPair_smul] at h
  exact h

theorem good_planeD (h : tube s a) : Good (planeD p g w γ) s a := by
  have hD := good_regularD p g w γ hw h
  have ho : IsOpen domain₂ := isOpen_lt continuous_const continuous_re
  have hb := (base_diff g w hw).differentiableAt (ho.mem_nhds (tube_domain h))
  constructor
  · exact ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_snd)).mul hD.1).sub
      (hb.continuousAt.comp (x := (s,a)) (f := Prod.fst) continuousAt_fst)
  · rintro u v du dv t rfl rfl
    exact (((dv.mul ((differentiable_const _).sub dv) t).mul
      (hD.2 u v du dv t rfl rfl)).sub (hb.comp t (du t)))

end
end RamifiedSiegelSeries.Spherical.Flag

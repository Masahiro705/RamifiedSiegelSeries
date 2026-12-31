module

public import RamifiedSiegelSeries.FlagQuadraticOverlap
public import RamifiedSiegelSeries.FlagSums

/-! # Analytic quadratic flags, including the joins of the Weyl chambers -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Complex

namespace Flag.Good
variable {x y : ℂ} {f g : ℂ → ℂ → ℂ}

theorem mul (h : Good f x y) (k : Good g x y) : Good (fun u v => f u v * g u v) x y :=
  ⟨h.1.mul k.1,fun u v hu hv z h₁ h₂ =>
    (h.2 u v hu hv z h₁ h₂).mul (k.2 u v hu hv z h₁ h₂)⟩

theorem add (h : Good f x y) (k : Good g x y) : Good (fun u v => f u v + g u v) x y :=
  ⟨h.1.add k.1,fun u v hu hv z h₁ h₂ =>
    (h.2 u v hu hv z h₁ h₂).add (k.2 u v hu hv z h₁ h₂)⟩

theorem sub (h : Good f x y) (k : Good g x y) : Good (fun u v => f u v - g u v) x y :=
  ⟨h.1.sub k.1,fun u v hu hv z h₁ h₂ =>
    (h.2 u v hu hv z h₁ h₂).sub (k.2 u v hu hv z h₁ h₂)⟩

theorem const (c : ℂ) : Good (fun _ _ => c) x y :=
  ⟨continuousAt_const,fun _ _ _ _ _ _ _ => differentiableAt_const _⟩

theorem left : Good (fun u _ => u) x y := ⟨continuousAt_fst,fun _ _ du _ t _ _ => du t⟩

theorem right : Good (fun _ v => v) x y := ⟨continuousAt_snd,fun _ _ _ dv t _ _ => dv t⟩

theorem post (h : Good f x y) {k : ℂ → ℂ} (hk : Differentiable ℂ k) :
    Good (fun u v => k (f u v)) x y :=
  ⟨hk.continuous.continuousAt.comp h.1,fun u v hu hv z h₁ h₂ =>
    (hk _).comp z (h.2 u v hu hv z h₁ h₂)⟩

theorem plane_pull (h : Good f ((x+y)/2+3/4) (x-y+1/2)) :
    Good (fun u v => f ((u+v)/2+3/4) (u-v+1/2)) x y :=
  h.transform x y (fun t => (t.1+t.2)/2+3/4) (fun t => t.1-t.2+1/2)
    (by fun_prop) (by fun_prop) (by intros; dsimp; fun_prop)
    (by intros; dsimp; fun_prop) rfl rfl

theorem line_pull (h : Good f (x+1) (y+1/2)) :
    Good (fun u v => f (u+1) (v+1/2)) x y :=
  h.transform x y (fun t => t.1+1) (fun t => t.2+1/2)
    (by fun_prop) (by fun_prop) (by intros; dsimp; fun_prop)
    (by intros; dsimp; fun_prop) rfl rfl

end Flag.Good
end RamifiedSiegelSeries.Spherical


namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

namespace Coordinates
open Matrix
variable (C : Coordinates p ω) (g : Sp 2 ℝ)

variable (m i : Bool) {x y : ℂ}

theorem P_good (h : planeRegion x y) : Good (C.P g m i) x y := by
  have l := Good.left (x := x) (y := y)
  have r := Good.right (x := x) (y := y)
  have t := l.add r
  have u := l.sub r
  have hw := W_diff p C.h2
  have he (j : Fin (2+1)) :=
    (good_cleared g _ (planeWeight_bound (.inl C.tame) j) (plane_tube h)).plane_pull
  have hD := (good_planeD p g _ C.rotP (planeWeight_bound (.inl C.tame) 1) (plane_tube h)).plane_pull
  have hz := (((t.post (q_diff p)).mul (t.post Z_diff)).mul (l.post hw)).mul (r.post hw)
  have hz' := hz.mul (u.post (show Differentiable ℂ (fun z : ℂ => z^2) by fun_prop))
  cases i
  · cases m
    · exact hz'.mul ((Good.const (gaussFactor p)).mul (he 1))
    exact hz'.mul ((Good.const (gaussFactor p)).mul
      (((Good.const (q p (1/2)*(1+p))).mul hD).sub
        (((Good.const (p:ℂ)).mul ((u.post (q_diff p)).add
          ((u.post differentiable_id.neg).post (q_diff p)))).mul (he 1))))
  exact hz'.mul ((t.post (scale_diff p m)).mul ((he 2).add
    ((Good.const ((p:ℂ)*coeff p m)).mul (he 0))))

theorem R_good (h : lineRegion x y) : Good (C.R g m i) x y := by
  have l := Good.left (x := x) (y := y)
  have r := Good.right (x := x) (y := y)
  have t := l.add r
  have u := l.sub r
  have hA (j) := (good_lineA p g _ C.rot (C.bound j) C.h2 (line_tube h)).line_pull
  have hB (j) := (good_lineB p g _ C.rot (C.bound j) C.h2 (line_tube h)).line_pull
  have hz := (((t.post (q_diff p)).mul (u.post Z_diff)).mul (t.post Z_diff)).mul
    (l.post (W_diff p C.h2))
  cases i
  · exact hz.mul (((Good.const (gaussFactor p)).mul (u.post (scale_diff p m))).mul
      ((hB false).add ((Good.const (coeff p m)).mul (hA true))))
  exact hz.mul ((t.post (scale_diff p m)).mul ((hA false).add
    ((Good.const ((p:ℂ)*coeff p m)).mul (hB true))))

def pair : Twin where
  P := C.P g m
  L := C.R g m
  swap := C.P_swap g m
  flip := C.R_flip g m
  overlap := C.overlap g m
  plane := C.P_good g m
  line := C.R_good g m

end Coordinates

end RamifiedSiegelSeries.Spherical.QuadraticTwo

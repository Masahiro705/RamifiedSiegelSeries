module

public import RamifiedSiegelSeries.FlagSumsRotate
public import RamifiedSiegelSeries.GlobalFlagGluing
public import RamifiedSiegelSeries.GlobalPrimitiveFE

/-!
# Twisted line charts and the index-p plane chart

The changes of integral basis can be chosen separately on each fibre.
The index-p plane chart is normalized using the unimodular form of the
sublattice, so it has exact symmetry about a = 1/2.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex Matrix
open scoped UpperHalfPlane MatrixGroups

def outer {ι : Type} (H : ι → ℝ) (w : ι → ℂ) (F : ι → ℂ → ℂ) (s a : ℂ) :=
  (∑' i, w i * (H i : ℂ)^(-s) * F i a) / 2

variable (p : ℕ) [Fact p.Prime] (g : Sp 2 ℝ)

section
variable (w : Line → ℂ) (γ : Line → SL(2,ℤ))

def lineA := outer (L g) w (fun l =>
  Elliptic.cuspA p (Elliptic.legendre p) ((γ l)⁻¹ • lineShape g (frame l)))

def lineB := outer (L g) w (fun l b => (p:ℂ)^(-b) *
  Elliptic.cuspB p (Elliptic.legendre p) ((γ l)⁻¹ • lineShape g (frame l)) b)

theorem lineA_reflection (h2 : p ≠ 2) (s b : ℂ) :
    Elliptic.gaussFactor p * lineA p g w γ s (1-b) =
      (p:ℂ)^(2*b) * lineB p g w γ s b := by
  unfold lineA lineB outer
  rw [← mul_div_assoc,← mul_div_assoc,← tsum_mul_left,← tsum_mul_left]
  congr 1
  refine tsum_congr fun l => ?_
  rw [mul_left_comm,Elliptic.ramified_reflection _ p h2,mul_left_comm ((p:ℂ)^(2*b)),
    ← mul_assoc ((p:ℂ)^(2*b)),← cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne p)),
    show 2*b + -b = b by ring]

end

section
variable (w : Plane → ℂ) (γ : Plane → SL(2,ℤ))

def regularD := outer (vol g) w (fun v =>
  (Elliptic.thetaPair (Elliptic.dilate p ((γ v)⁻¹ • shape g (liftFrame v)))).Λ₀)

def planeD (s a : ℂ) := a*(1-a) * regularD p g w γ s a - base g w s

theorem planeD_reflection (s a : ℂ) : planeD p g w γ s (1-a) = planeD p g w γ s a := by
  simp only [planeD,regularD,outer,Elliptic.regular_reflection,sub_sub_cancel]
  ring

theorem planeD_one (s : ℂ) : planeD p g w γ s 1 = -base g w s := by simp [planeD]

theorem good_cleared (hw : ∀ v, ‖w v‖ ≤ 1) {s a : ℂ} (h : tube s a) :
    Good (cleared g w) s a := by
  refine ⟨cleared_continuous g w hw h,?_⟩
  rintro u v hu hv t rfl rfl
  exact (cleared_holomorphic g w hw hu hv).differentiableAt
    ((tube_open hu hv).mem_nhds (x := t) h)

end
end RamifiedSiegelSeries.Spherical.Flag

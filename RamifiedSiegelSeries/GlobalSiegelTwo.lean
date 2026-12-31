module

public import RamifiedSiegelSeries.GlobalFlagUniqueness
public import RamifiedSiegelSeries.GlobalHartogsExtension

/-!
# Meromorphic continuation and functional equation of the spherical Siegel series in degree two

Specialize the entire, pole-cleared flag completion to its Levi residue.
The reflection on this line is the negative transposition in Weyl coordinates.
The standard completed factors are ξ(2s) ξ(4s−2).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Complex Filter Topology

variable (g : Sp 2 ℝ)

namespace Flag

/-- The input to the integral is assembled from the two actual lattice sums.
Its value in the omitted central box does not enter the integral. -/
def globalExtension : Extension g where
  F := Hartogs.extend (exterior g)
  diff _ _ hu hv := Hartogs.extend_diff (exterior_good g) hu hv
  seed _ _ hy := Hartogs.extend_eq (exterior_good g) hy

theorem base_one (s : ℂ) : base g 1 s = series g s := by
  rw [base_eq,series,show (1 : Plane → ℂ) = (fun _ => 1) from rfl,weighted_one]

/-- The entire numerator of the Siegel series. -/
def numerator (s : ℂ) := -4 * (globalExtension g).F (s-1/2) (s-1)

theorem numerator_diff : Differentiable ℂ (numerator g) :=
  ((globalExtension g).diff _ _ (differentiable_id.sub_const (1/2))
    (differentiable_id.sub_const 1)).const_mul _

theorem numerator_reflect (s : ℂ) : numerator g (3/2-s) = numerator g s := by
  unfold numerator
  rw [show 3/2-s-1/2 = -(s-1) by ring,show 3/2-s-1 = -(s-1/2) by ring,
    Extension.neg,Extension.swap,Extension.neg]

theorem numerator_residue {s : ℂ} (hs : 5/2 < s.re) :
    numerator g s = siegelFactor s * series g s := by
  have h : planeRegion (s-1/2) (s-1) := by
    unfold planeRegion
    norm_num
    exact ⟨by linarith,by linarith,by linarith⟩
  rw [numerator,Extension.plane _ h,planeChart,show s-1/2-(s-1) = 1/2 by ring,
    show s-1/2+(s-1) = 2*s-3/2 by ring,show (2*s-3/2)/2+3/4 = s by ring,
    show (1:ℂ)/2+1/2 = 1 by norm_num,cleared,base_one,siegelFactor]
  ring

theorem numerator_eq {s : ℂ} (hs : s ∈ domain₂) :
    numerator g s = siegelFactor s * series g s := by
  have h : DifferentiableOn ℂ (series g) domain₂ := by
    rw [← show base g 1 = series g from funext (base_one g)]
    exact base_diff g 1 (by simp)
  have ho : IsOpen domain₂ := isOpen_lt continuous_const continuous_re
  exact right_unique (f := numerator g) (h := fun z => siegelFactor z * series g z)
    (fun z _ => numerator_diff g z)
    (fun z hz => (siegelFactor_diff z).mul (h.differentiableAt (ho.mem_nhds hz)))
    (fun _ _ hz => numerator_residue g (by linarith)) s hs

end Flag

open RamifiedSiegelSeries.Spherical.Flag

/-- At denominator zeros use the meromorphic germ, independently of
the point value assigned by total division. -/
def continued₂ (s : ℂ) := numerator g s / siegelFactor s

theorem continued₂_eq {s : ℂ} (hs : s ∈ domain₂) :
    continued₂ g s = series g s := by
  rw [continued₂,numerator_eq g hs,mul_div_cancel_left₀ _ (siegelFactor_ne hs)]

theorem continued₂_cosets {s : ℂ} (hs : s ∈ domain₂) :
    continued₂ g s = ∑' c : Coset 2, (volSq c.out g : ℂ)^(-s) := by
  rw [continued₂_eq g hs,series_eq_cosets_two g hs]

theorem continued₂_meromorphic : Meromorphic (continued₂ g) :=
  quotient_meromorphic (numerator_diff g)

theorem continued₂_germ (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, standardFactor (3/2-t) * continued₂ g (3/2-t) =
      standardFactor t * continued₂ g t :=
  quotient_reflection_germ (numerator_reflect g) s

theorem continued₂_reflection {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1/2)
    (h₂ : s ≠ 1) (h₃ : s ≠ 3/2)
    (h : siegelFactor s ≠ 0) (h' : siegelFactor (3/2-s) ≠ 0) :
    standardFactor (3/2-s) * continued₂ g (3/2-s) =
      standardFactor s * continued₂ g s :=
  quotient_reflection (numerator_reflect g) h₀ h₁ h₂ h₃ h h'

/-- A single unconditional statement including the parabolic normalization,
continuation, and the functional equation as an equality of germs everywhere. -/
theorem siegel_two_functional_equation :
    ∃ E : ℂ → ℂ, Meromorphic E ∧
      (∀ s ∈ domain₂, E s = ∑' c : Coset 2, (volSq c.out g : ℂ)^(-s)) ∧
      ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s,
        (completedRiemannZeta (2*(3/2-t)) * completedRiemannZeta (4*(3/2-t)-2)) *
          E (3/2-t) =
        (completedRiemannZeta (2*t) * completedRiemannZeta (4*t-2)) * E t :=
  ⟨continued₂ g,continued₂_meromorphic g,fun _ hs => continued₂_cosets g hs,continued₂_germ g⟩

end RamifiedSiegelSeries.Spherical

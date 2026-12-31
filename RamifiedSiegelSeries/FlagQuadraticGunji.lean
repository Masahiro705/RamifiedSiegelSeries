module

public import RamifiedSiegelSeries.FlagQuadraticReflection
public import RamifiedSiegelSeries.FlagQuadraticStandard

/-!
# Gunji's degree-two global functional equation for the even quadratic character

The independent variable is the classical s. The p-adic parameter is
X = p^(2s) and the normalizing scalar in gamma is p^(-1/2).
The standard completion uses the primitive Dirichlet L-function and
one Riemann zeta factor. No regularity at spectral collisions is assumed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

open Matrix Filter Topology PrimeTwo

namespace Coordinates
variable (C : Coordinates p ω) (i : Fin (2+1)) (g : Sp 2 ℝ) (s : ℂ)

/-- The original cusp series, continued from the right half-plane. -/
def E := C.continued g i

theorem E_meromorphic : Meromorphic (C.E i g) := C.continued_meromorphic g i

theorem E_eq {t : ℂ} (ht : t ∈ domain₂) :
    C.E i g t = levelSeries p ω i g t := C.continued_eq g i ht

def characteristic :=
  Gunji.completed p (X p s) 1 (epsilon p) (C.vector g (standard p) s) i

theorem characteristic_meromorphic : Meromorphic (C.characteristic i g) :=
  meromorphic_completed p C.E C.E_meromorphic (epsilon p) (standard p)
    (standard_meromorphic p C.h2) i g

theorem characteristic_eq {t : ℂ} (ht : t ∈ domain₂) :
    C.characteristic i g t = Gunji.gamma p (X p t) (epsilon p) i.val *
      (standard p t * ∑ j, Gunji.B p (X p t) 1 2 i j * levelSeries p ω j g t) := by
  simp only [characteristic,Gunji.completed,Matrix.mulVec,dotProduct,vector,
    C.continued_eq g _ ht,Finset.mul_sum,mul_left_comm (standard p t)]

theorem characteristic_germ :
    ∀ᶠ t in 𝓝[≠] s, ∀ j : Fin (2+1),
      C.characteristic j g (3/2-t) = C.characteristic j.rev g t :=
  C.reversal g (standard p) s (standard_cross p C.even C.h2 s)

theorem cusp_germ :
    ∀ᶠ t in 𝓝[≠] s, C.vector g (standard p) (3/2-t) =
      Gunji.reflection p (X p t) (X p (3/2-t)) 1 (epsilon p) 2 *ᵥ
        C.vector g (standard p) t :=
  C.reflection g (standard p) s (standard_cross p C.even C.h2 s)

theorem characteristic_up :
    ∀ᶠ t in 𝓝[≠] s, X p t * classicalUp p (fun x => C.characteristic i x t) g =
      Gunji.eigen p (X p t) 2 i * C.characteristic i g t :=
  transfer_eigen C.E C.E_meromorphic C.E_eq C.tame C.h2 C.parity (epsilon p) (standard p) i g s

theorem continued_up :
    ∀ᶠ t in 𝓝[≠] s, X p t * classicalUp p (fun x => C.E i x t) g =
      ∑ j, Gunji.M p (X p t) 1 2 i j * C.E j g t :=
  transfer_up C.E C.E_meromorphic C.E_eq C.tame C.h2 C.parity i g s

theorem continued_fricke :
    ∀ᶠ t in 𝓝[≠] s, C.E i.rev (realFricke p g) t =
      X p t * ((X p t)⁻¹ ^ i.val * C.E i g t) :=
  transfer_fricke C.E C.E_meromorphic C.E_eq C.tame C.h2 C.parity i g s

theorem continued_left {γ : Sp 2 ℤ} (hγ : GlobalHecke.Gamma p γ.val) :
    ∀ᶠ t in 𝓝[≠] s, ω (γ.val.toBlocks₂₂.det : ℚ_[p]) *
      C.E i (realSp γ * g) t = C.E i g t :=
  transfer_left C.E C.E_meromorphic C.E_eq C.tame i g s hγ

theorem continued_right (k : Sp 2 ℝ) (hk : k.val*k.valᵀ = 1) :
    C.E i (g*k) =ᶠ[𝓝[≠] s] C.E i g :=
  transfer_right C.E C.E_meromorphic C.E_eq C.tame i g s k hk

end Coordinates

/-- Absolute convergence of the original parabolic coset sums, meromorphic
continuation, the completed cusp matrix and the reversal in Gunji's basis. -/
theorem quadratic_two_functional_equation (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω)
    (he : ω (-1) = 1) (g : Sp 2 ℝ) :
    ∃ E : Fin (2+1) → ℂ → ℂ, (∀ i, Meromorphic (E i)) ∧
      (∀ i, ∀ s ∈ domain₂, HasSum (fun c : Coset 2 =>
        weight (p:ℤ_[p]) ω i c.out * (volSq c.out g : ℂ)^(-s)) (E i s)) ∧
      let V := fun s i => standard p s * E i s
      let H := fun s => Gunji.completed p (X p s) 1 (epsilon p) (V s)
      (∀ i, Meromorphic (fun s => H s i)) ∧
      ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s,
        V (3/2-t) = Gunji.reflection p (X p t) (X p (3/2-t)) 1 (epsilon p) 2 *ᵥ V t ∧
        ∀ i, H (3/2-t) i = H t i.rev := by
  let C := coordinates h2 hω he
  refine ⟨fun i => C.E i g,fun i => C.E_meromorphic i g,
    fun i _ hs => C.continued_hasSum g i hs,fun i => C.characteristic_meromorphic i g,?_⟩
  intro s
  exact (C.cusp_germ g s).and (C.characteristic_germ g s)

end RamifiedSiegelSeries.Spherical.QuadraticTwo

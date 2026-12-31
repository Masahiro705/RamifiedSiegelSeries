module

public import RamifiedSiegelSeries.FlagGunjiActionBase

/-!
# Transfer of the quadratic automorphy, Fricke, and Hecke equations

The equations hold as equalities of punctured germs at every parameter,
including collisions of the eigenvalues of the auxiliary operator.
The common scalar used to complete the three eigensections cancels
from the Hecke relation.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open Matrix Filter Topology Local GlobalHecke PrimeTwo

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}
    (V : Fin (2+1) → Sp 2 ℝ → ℂ → ℂ)
    (hm : ∀ i g, Meromorphic (V i g))
    (hinit : ∀ i g {s : ℂ}, s ∈ domain₂ → V i g s = levelSeries p ω i g s)
    (hω : TameQuadratic (p:ℤ_[p]) ω) (h2 : p ≠ 2) (he : ω (-1) = 1)

section
variable (i : Fin (2+1)) (g : Sp 2 ℝ) (s : ℂ)

include hm hinit hω

theorem transfer_left {γ : Sp 2 ℤ} (hγ : GlobalHecke.Gamma p γ.val) :
    ∀ᶠ t in 𝓝[≠] s, ω (γ.val.toBlocks₂₂.det : ℚ_[p]) * V i (realSp γ * g) t = V i g t := by
  refine degree_two_unique ((Meromorphic.const _).fun_mul (hm i _)) (hm i g) ?_ s
  intro t ht
  rw [hinit _ _ ht,hinit _ _ ht,levelSeries_eq p _ _ _ hω,levelSeries_eq p _ _ _ hω]
  exact cusp_left PadicInt.irreducible_p hω.unitParameter hω.2.1 hω.2.2.1 i g rfl hγ t

theorem transfer_right (k : Sp 2 ℝ) (hk : k.val*k.valᵀ = 1) :
    V i (g*k) =ᶠ[𝓝[≠] s] V i g := by
  refine degree_two_unique (hm i _) (hm i g) ?_ s
  intro t ht
  rw [hinit _ _ ht,hinit _ _ ht,levelSeries_eq p _ _ _ hω,levelSeries_eq p _ _ _ hω]
  exact cusp_right i g k hk t

include h2 he

theorem transfer_fricke :
    ∀ᶠ t in 𝓝[≠] s, V i.rev (realFricke p g) t =
      X p t * ((X p t)⁻¹ ^ i.val * V i g t) := by
  have hn : Meromorphic (fun t => (X p t)⁻¹ ^ i.val) := by
    have hd := (X_diff p).inv (X_ne p)
    exact fun t => ((hd.pow i.val).analyticAt t).meromorphicAt
  refine degree_two_unique (hm i.rev _) ((X_meromorphic p).fun_mul (hn.fun_mul (hm i g))) ?_ s
  intro t ht
  rw [hinit _ _ ht,hinit _ _ ht]
  simpa only [Nat.cast_ofNat,X] using fricke_even hω h2 he i g t

theorem transfer_up :
    ∀ᶠ t in 𝓝[≠] s,
      X p t * classicalUp p (fun x => V i x t) g =
        ∑ j, Gunji.M p (X p t) 1 2 i j * V j g t := by
  have hu : Meromorphic (fun t => classicalUp p (fun x => V i x t) g) := by
    unfold classicalUp
    exact (Meromorphic.fun_sum (fun _ _ => hm i _)).fun_div (Meromorphic.const _)
  have hn : Meromorphic (fun t => ∑ j, Gunji.M p (X p t) 1 2 i j * V j g t) :=
    Meromorphic.fun_sum fun j _ => Meromorphic.fun_mul
      (fun t => ((quadratic_M_diff p i j).analyticAt t).meromorphicAt) (hm j g)
  refine degree_two_unique ((X_meromorphic p).fun_mul hu) hn ?_ s
  intro t ht
  simp only [hinit _ _ ht]
  exact up_even hω h2 he i g ht

end

private theorem up_linear (p : ℕ) [Fact p.Prime] (a : Fin (2+1) → ℂ) (c : ℂ)
    (v : Sp 2 ℝ → Fin (2+1) → ℂ) (g : Sp 2 ℝ) :
    classicalUp p (fun x => c * ∑ j, a j * v x j) g =
      c * ∑ j, a j * classicalUp p (fun x => v x j) g := by
  unfold classicalUp
  rw [← Finset.mul_sum,mul_div_assoc,Finset.sum_comm,Finset.sum_div]
  simp_rw [← Finset.mul_sum,mul_div_assoc]

private theorem as_sum (p : ℕ) [Fact p.Prime] (ε c : ℂ) (i : Fin (2+1)) (g : Sp 2 ℝ) (t : ℂ) :
    Gunji.completed p (X p t) 1 ε (fun j => c * V j g t) i =
      (Gunji.gamma p (X p t) ε i.val * c) * ∑ j, Gunji.B p (X p t) 1 2 i j * V j g t := by
  simp only [Gunji.completed,mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_left_comm c]

include hm hinit hω h2 he in
theorem transfer_eigen (ε : ℂ) (F : ℂ → ℂ) (i : Fin (2+1)) (g : Sp 2 ℝ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s,
      X p t * classicalUp p (fun x =>
        Gunji.completed p (X p t) 1 ε (fun j => F t * V j x t) i) g =
      Gunji.eigen p (X p t) 2 i *
        Gunji.completed p (X p t) 1 ε (fun j => F t * V j g t) i := by
  filter_upwards [generic_germ p s,eventually_all.mpr
    (fun j => transfer_up V hm hinit hω h2 he j g s)] with t hg h
  let v (x : Sp 2 ℝ) (j : Fin (2+1)) := V j x t
  let b := Gunji.B p (X p t) 1 2
  let m := Gunji.M p (X p t) 1 2
  let c := Gunji.gamma p (X p t) ε i.val * F t
  have h₁ : X p t • (fun j => classicalUp p (fun x => v x j) g) = m *ᵥ v g :=
    funext h
  have h₂ : b * m = diagonal (Gunji.eigen p (X p t) 2) * b :=
    Gunji.B_mul_M 1 (good p) (hg.1.simple (good p))
  simp only [as_sum]
  rw [up_linear p (b i) c v g,mul_left_comm (X p t) c,mul_left_comm (Gunji.eigen _ _ _ _) c]
  congr 1
  change (X p t • (b *ᵥ fun j => classicalUp p (fun x => v x j) g)) i =
    Gunji.eigen p (X p t) 2 i * (b *ᵥ v g) i
  rw [← Matrix.mulVec_smul,h₁,mulVec_mulVec,h₂,← mulVec_mulVec,Matrix.mulVec_diagonal]

end RamifiedSiegelSeries.Spherical.QuadraticTwo

namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open Matrix PrimeTwo

theorem meromorphic_completed (p : ℕ) [Fact p.Prime]
    (V : Fin (2+1) → Sp 2 ℝ → ℂ → ℂ)
    (hm : ∀ i g, Meromorphic (V i g))
    (ε : ℂ) (F : ℂ → ℂ) (hF : Meromorphic F) (i : Fin (2+1)) (g : Sp 2 ℝ) :
    Meromorphic (fun t => Gunji.completed p (X p t) 1 ε (fun j => F t * V j g t) i) := by
  have h := X_meromorphic p
  have hγ : Meromorphic (fun t => Gunji.gamma p (X p t) ε i.val) := by
    unfold Gunji.gamma
    fun_prop
  have hB (j : Fin (2+1)) :
      Meromorphic (fun t => Gunji.B p (X p t) 1 2 i j) := by
    simp only [Gunji.B,Gunji.tri,of_apply,Gunji.b]
    split
    · unfold Gunji.d
      fun_prop
    exact Meromorphic.const _
  unfold Gunji.completed Matrix.mulVec dotProduct
  exact hγ.fun_mul (Meromorphic.fun_sum fun j _ =>
    (hB j).fun_mul (hF.fun_mul (hm j g)))

end RamifiedSiegelSeries.Spherical.QuadraticTwo

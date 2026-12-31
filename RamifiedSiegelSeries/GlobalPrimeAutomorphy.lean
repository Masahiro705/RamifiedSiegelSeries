module

public import RamifiedSiegelSeries.GlobalSiegelCompletion
public import RamifiedSiegelSeries.GlobalPrimeReflection
public import RamifiedSiegelSeries.GlobalCompareTrivialFricke

/-! # Automorphy, Fricke, and the Hecke action after meromorphic continuation -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Matrix Filter Topology Local GlobalHecke
variable (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2)
    (i : Fin 3) (g : Sp 2 ℝ) (s : ℂ)

theorem X_meromorphic : Meromorphic (X p) := fun t => ((X_diff p).analyticAt t).meromorphicAt

include h2

theorem continued_unique {E : ℂ → ℂ} (hm : Meromorphic E)
    (h : ∀ t ∈ domain₂, E t = levelSeries p 1 i g t) :
    E =ᶠ[𝓝[≠] s] continued p i g :=
  degree_two_unique hm (continued_meromorphic p i g)
    (fun t ht => (h t ht).trans (continued_eq p h2 i g ht).symm) s

theorem continued_left {γ : Sp 2 ℤ} (hγ : GlobalHecke.Gamma p γ.val) :
    continued p i (realSp γ * g) =ᶠ[𝓝[≠] s] continued p i g := by
  apply continued_unique p h2 i g s (continued_meromorphic _ _ _)
  intro t ht
  rw [continued_eq p h2 _ _ ht,levelSeries_one,levelSeries_one]
  have hu : UnitParameter ℤ_[p] (1 : ℚ_[p] → ℂ) := by simp [UnitParameter]
  simpa using cusp_left PadicInt.irreducible_p hu (by simp) (by simp) i g rfl hγ t

theorem continued_right (k : Sp 2 ℝ) (hk : k.val*k.valᵀ = 1) :
    continued p i (g*k) =ᶠ[𝓝[≠] s] continued p i g := by
  apply continued_unique p h2 i g s (continued_meromorphic _ _ _)
  intro t ht
  rw [continued_eq p h2 _ _ ht,levelSeries_one,levelSeries_one]
  exact cusp_right i g k hk t

theorem continued_fricke :
    ∀ᶠ t in 𝓝[≠] s, continued p i.rev (realFricke p g) t =
      X p t * ((X p t)⁻¹ ^ i.val * continued p i g t) := by
  have hm : Meromorphic (fun t => (X p t)⁻¹ ^ i.val) := by
    have hd := (X_diff p).inv (X_ne p)
    exact fun t => ((hd.pow i.val).analyticAt t).meromorphicAt
  refine degree_two_unique (continued_meromorphic p i.rev (realFricke p g))
    ((X_meromorphic p).fun_mul (hm.fun_mul (continued_meromorphic p i g))) ?_ s
  intro t ht
  rw [continued_eq p h2 _ _ ht,continued_eq p h2 _ _ ht]
  simpa only [Nat.cast_ofNat,X] using trivialSeries_fricke (n := 2) p h2 i g t

theorem continued_up :
    ∀ᶠ t in 𝓝[≠] s,
      X p t * classicalUp p (fun x => continued p i x t) g =
        ∑ j, Gunji.Trivial.M p (X p t) 2 i j * continued p j g t := by
  have hm : Meromorphic (fun t => classicalUp p (fun x => continued p i x t) g) := by
    unfold classicalUp
    exact (Meromorphic.fun_sum (fun _ _ => continued_meromorphic p i _)).fun_div
      (Meromorphic.const _)
  have hn : Meromorphic (fun t => ∑ j, Gunji.Trivial.M p (X p t) 2 i j * continued p j g t) :=
    Meromorphic.fun_sum fun j _ => Meromorphic.fun_mul
      (fun t => ((M_diff p i j).analyticAt t).meromorphicAt) (continued_meromorphic p j g)
  refine degree_two_unique ((X_meromorphic p).fun_mul hm) hn ?_ s
  intro t ht
  simp only [continued_eq p h2 _ _ ht,X]
  exact classicalUp_trivial_two i g p h2 ht

theorem continued_sum :
    ∀ᶠ t in 𝓝[≠] s, ∑ i, continued p i g t = continued₂ g t := by
  have hm : Meromorphic (fun t => ∑ j, continued p j g t) :=
    Meromorphic.fun_sum fun j _ => continued_meromorphic p j g
  refine degree_two_unique hm (continued₂_meromorphic g) ?_ s
  intro t ht
  simp only [continued_eq p h2 _ _ ht,continued₂_eq g ht]
  exact sum_levelSeries p h2 g ht

end RamifiedSiegelSeries.Spherical.PrimeTwo

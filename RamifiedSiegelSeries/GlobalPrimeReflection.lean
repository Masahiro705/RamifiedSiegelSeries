module

public import RamifiedSiegelSeries.GlobalPrimeExtension
public import RamifiedSiegelSeries.GlobalSiegelTwo

/-!
# Level-p meromorphic continuation and matrix functional equation in genus two

We apply the first three iterates of the real Hecke average to the
spherical continuation, then invert the orbit matrix. The reflection
matrix is the change of basis between the Hecke translates at reflected
parameters. The equality of germs allows singular parameters.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Matrix Filter RamifiedSiegelSeries.Spherical.Flag Local
open scoped Topology
variable (p : ℕ) [Fact p.Prime]

def continued := extension p continued₂

theorem continued_eq (h2 : p ≠ 2) (i : Fin 3) (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    continued p i g s = levelSeries p 1 i g s :=
  extension_eq p continued₂ (fun x _ => continued₂_eq x) h2 i g hs

theorem continued_meromorphic (i : Fin 3) (g : Sp 2 ℝ) :
    Meromorphic (continued p i g) :=
  extension_meromorphic p continued₂ continued₂_meromorphic i g

def reflection (s : ℂ) := (A p (3/2-s))⁻¹ * A p s

theorem X_reflection (s : ℂ) : X p (3/2-s) = (p:ℂ)^3 / X p s := by
  rw [X,X,show 2*((3:ℂ)/2-s) = 3-2*s by ring,Complex.cpow_sub _ _ (p_ne p)]
  norm_num

omit [Fact p.Prime] in
theorem reflection_involutive {s : ℂ}
    (hs : (A p s).det ≠ 0) (ht : (A p (3/2-s)).det ≠ 0) :
    reflection p (3/2-s) * reflection p s = 1 := by
  rw [reflection,reflection,sub_sub_cancel,Matrix.mul_assoc,← Matrix.mul_assoc (A p (3/2-s)),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs)]

theorem reflection_meromorphic (i j : Fin 3) :
    Meromorphic (fun s => reflection p s i j) := by
  simp only [reflection,Matrix.mul_apply]
  refine Meromorphic.fun_sum fun r _ => Meromorphic.fun_mul ?_ ?_
  · exact fun s => (inverse_meromorphic p i r (3/2-s)).comp_analyticAt
      (g := fun t => 3/2-t) (by fun_prop)
  exact fun s => ((A_diff p r j).analyticAt s).meromorphicAt

theorem orbit_germ (k : ℕ) (g : Sp 2 ℝ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s,
      standardFactor (3/2-t) * orbit p continued₂ k g (3/2-t) =
        standardFactor t * orbit p continued₂ k g t := by
  induction k generalizing g with
  | zero => exact continued₂_germ g s
  | succ k ih =>
    filter_upwards [eventually_all.mpr (fun S : Sym 2 (ZMod p) =>
      ih ((heckePair S).real * g))] with t ht
    simp only [orbit_succ,classicalUp,← mul_div_assoc,Finset.mul_sum,ht]

theorem orbit_reflection (k : ℕ) (g : Sp 2 ℝ) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1/2)
    (h₂ : s ≠ 1) (h₃ : s ≠ 3/2) (h : siegelFactor s ≠ 0) (h' : siegelFactor (3/2-s) ≠ 0) :
    standardFactor (3/2-s) * orbit p continued₂ k g (3/2-s) =
      standardFactor s * orbit p continued₂ k g s := by
  induction k generalizing g with
  | zero => exact continued₂_reflection g h₀ h₁ h₂ h₃ h h'
  | succ k ih => simp only [orbit_succ,classicalUp,← mul_div_assoc,Finset.mul_sum,ih]

def completedVector (g : Sp 2 ℝ) (s : ℂ) : Fin 3 → ℂ :=
  fun i => standardFactor s * continued p i g s

theorem completedVector_meromorphic (i : Fin 3) (g : Sp 2 ℝ) :
    Meromorphic (fun s => completedVector p g s i) :=
  standardFactor_meromorphic.fun_mul (continued_meromorphic p i g)

private theorem transfer (g : Sp 2 ℝ) {s : ℂ} (hs : (A p s).det ≠ 0)
    (h : ∀ i : Fin 3, standardFactor (3/2-s) * orbit p continued₂ i.val g (3/2-s) =
      standardFactor s * orbit p continued₂ i.val g s) :
    completedVector p g (3/2-s) = reflection p s *ᵥ completedVector p g s := by
  have he : standardFactor (3/2-s) • values p continued₂ g (3/2-s) =
      standardFactor s • values p continued₂ g s := funext h
  have hc (t) : completedVector p g t =
      (A p t)⁻¹ *ᵥ (standardFactor t • values p continued₂ g t) := by
    rw [mulVec_smul]
    rfl
  rw [hc,hc,he,reflection,mulVec_mulVec,Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),Matrix.mul_one]

theorem continued_germ (g : Sp 2 ℝ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, completedVector p g (3/2-t) =
      reflection p t *ᵥ completedVector p g t := by
  filter_upwards [det_A_ne_germ p s,eventually_all.mpr
    (fun i : Fin 3 => orbit_germ p i.val g s)] with t ht h
  exact transfer p g ht h

theorem continued_reflection (g : Sp 2 ℝ) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1/2)
    (h₂ : s ≠ 1) (h₃ : s ≠ 3/2) (h : siegelFactor s ≠ 0) (h' : siegelFactor (3/2-s) ≠ 0)
    (hs : (A p s).det ≠ 0) :
    completedVector p g (3/2-s) = reflection p s *ᵥ completedVector p g s :=
  transfer p g hs (fun i => orbit_reflection p i.val g h₀ h₁ h₂ h₃ h h')

end RamifiedSiegelSeries.Spherical.PrimeTwo

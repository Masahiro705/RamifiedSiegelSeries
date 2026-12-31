module

public import RamifiedSiegelSeries.GlobalPrimeAutomorphy
public import RamifiedSiegelSeries.GlobalFlagPrime

/-! # A denominator-free reflection at every parameter for all three cusps -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Matrix Filter Topology RamifiedSiegelSeries.Spherical.Flag

variable (p : ℕ) [Fact p.Prime] (g : Sp 2 ℝ)

def denominator (s : ℂ) := (A p s).det * siegelFactor s
def entireVector (s : ℂ) := (A p s).adjugate *ᵥ values p numerator g s

theorem denominator_diff : Differentiable ℂ (denominator p) :=
  (det_A_diff p).mul siegelFactor_diff

theorem denominator_ne {s : ℂ} (hs : s ∈ domain₂) : denominator p s ≠ 0 :=
  mul_ne_zero (det_A_ne p hs) (siegelFactor_ne hs)

theorem orbit_entire (k : ℕ) : Differentiable ℂ (orbit p numerator k g) := by
  induction k generalizing g with
  | zero => exact numerator_diff g
  | succ k ih =>
    simp only [orbit_succ,classicalUp]
    exact (Differentiable.fun_sum fun _ _ => ih _).div_const _

theorem entireVector_diff (i : Fin 3) :
    Differentiable ℂ (fun s => entireVector p g s i) := by
  simp only [entireVector,mulVec,dotProduct,values]
  exact Differentiable.fun_sum fun j _ => (adj_diff p i j).mul (orbit_entire p g j.val)

theorem orbit_quotient (k : ℕ) (s : ℂ) :
    orbit p continued₂ k g s = orbit p numerator k g s / siegelFactor s := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [orbit_succ,classicalUp,ih,← Finset.sum_div]
    ring

theorem continued_quotient (i : Fin 3) (s : ℂ) :
    continued p i g s = entireVector p g s i / denominator p s := by
  simp only [continued,extension,entireVector,denominator,values,mulVec,dotProduct,
    Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,orbit_quotient,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem values_reflect (s : ℂ) :
    values p numerator g (3/2-s) = values p numerator g s := by
  have h (k : ℕ) (x : Sp 2 ℝ) :
      orbit p numerator k x (3/2-s) = orbit p numerator k x s := by
    induction k generalizing x with
    | zero => exact numerator_reflect x s
    | succ k ih => simp only [orbit_succ,classicalUp,ih]
  exact funext fun i => h i.val g

/-- This identity uses no inverse, division, generic spectrum, or exclusion
of zeros. Both sides are values of entire vector functions. -/
theorem entireVector_reflect (s : ℂ) :
    (A p s).det • entireVector p g (3/2-s) =
      ((A p (3/2-s)).adjugate * A p s) *ᵥ entireVector p g s := by
  rw [entireVector,entireVector,values_reflect,mulVec_mulVec,Matrix.mul_assoc,
    Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,smul_mulVec]

theorem continued_hasSum (h2 : p ≠ 2) (i : Fin 3) {s : ℂ} (hs : s ∈ domain₂) :
    HasSum (fun c : Coset 2 =>
      weight (p:ℤ_[p]) (1:ℚ_[p] → ℂ) i c.out * (volSq c.out g : ℂ)^(-s))
      (continued p i g s) := by
  have hw := PrimeCharacter.trivial p
  rw [continued_eq p h2 i g hs,trivial_cosets_two i g p hs]
  refine Summable.hasSum (Summable.of_norm_bounded (continued₂_hasSum g hs).summable.norm ?_)
  intro c
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (weight_norm PadicInt.irreducible_p hw.unitParameter hw.tame hw.square i c.out)

/-- Meromorphic continuation and functional equation of the original
prime-level parabolic sums, expressed in their original cusp coordinates. -/
theorem prime_two_functional_equation (h2 : p ≠ 2) :
    ∃ E : Fin 3 → ℂ → ℂ, (∀ i, Meromorphic (E i)) ∧
      (∀ i, ∀ s ∈ domain₂, HasSum (fun c : Coset 2 =>
        weight (p:ℤ_[p]) (1:ℚ_[p] → ℂ) i c.out * (volSq c.out g : ℂ)^(-s)) (E i s)) ∧
      ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s,
        (fun i => standardFactor (3/2-t) * E i (3/2-t)) =
          ((A p (3/2-t))⁻¹ * A p t) *ᵥ (fun i => standardFactor t * E i t) :=
  ⟨fun i => continued p i g,fun i => continued_meromorphic p i g,
    fun i _ hs => continued_hasSum p g h2 i hs,continued_germ p g⟩

end RamifiedSiegelSeries.Spherical.PrimeTwo

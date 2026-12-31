module

public import RamifiedSiegelSeries.GunjiRegular
public import RamifiedSiegelSeries.TrivialGaussian

/-!
# The step coefficient in Gunji's trivial-character recursion

Removing the monomial T^(e+1) leaves a polynomial of degree at most two.
Its constant term cannot vanish, independently of the parity of the
other elementary divisors. Raising the same exponent twice more multiplies
the coefficient by a fixed geometric ratio.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Insertion Polynomial Filter
open scoped Topology

variable {m e : ℕ} {A : Fin m → ℕ}

/-- The three-layer coefficient in the normalization of the Jacquet integral. -/
def stepCoefficient (p : Params) (u : Fin m → ℂ) (v : ℂ) (A : Fin m → ℕ) (e : ℕ) : ℂ :=
  Insertion.P p A u (e+1) *
      (if (r A (e+1)+1) % 2 = 1 then 1 - p.q ^ (m+1) * p.T ^ 2
       else Insertion.L p v * (p.q ^ (m+2) * p.T ^ 2 - 1)) +
    Insertion.P p A u (e+2) * U p (r A (e+2)+1)

theorem step_pair (p : Params) (hz : p.z ≠ 0) (hpi : p.pi ^ 2 = 1) (hA : ∀ i, A i ≤ e)
    (u : Fin m → ℂ) (v : ℂ) :
    oneStepCoeff p A u v (e+1) + oneStepCoeff p A u v e =
      stepCoefficient p u v A e := by
  have h1 (i : Fin m) := (hA i).trans (Nat.le_succ e)
  have hr : r A (e+1+2) = r A (e+1) := by
    have hpar (i : Fin m) : (e+1+2 - A i) % 2 = (e+1 - A i) % 2 := by
      have := hA i
      omega
    simp only [r,hpar]
  unfold oneStepCoeff
  rw [P_add_two p u hpi h1, hr, stepCoefficient]
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  by_cases ho : (r A (e+1)+1) % 2 = 1
  · simp only [U, V, ho, ite_true, pow_succ p.q (m+1)]
    field_simp
    ring
  · simp only [U, V, ho, ite_false]
    ring

private def stepPoly (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v : ℂ) (e : ℕ) : ℂ[X] :=
  let p₁ := { p with T := 1 }
  C (Insertion.P p₁ A u (e+1)) *
    (if (r A (e+1)+1) % 2 = 1 then 1 - C (p.q ^ (m+1)) * X^2
      else C (Insertion.L p v) * (C (p.q ^ (m+2)) * X^2 - 1)) +
    X * C (Insertion.P p₁ A u (e+2) * U p (r A (e+2)+1))

private theorem stepPoly_eval (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v : ℂ) (e : ℕ)
    (t : ℂ) :
    stepCoefficient { p with T := t } u v A e =
      t^(e+1) * (stepPoly p A u v e).eval t := by
  have he (k : ℕ) : Insertion.P { p with T := t } A u k =
      t^k * Insertion.P { p with T := 1 } A u k := by
    simp only [Insertion.P,mul_one,mul_pow]
    ring
  by_cases h : (r A (e+1)+1) % 2 = 1 <;>
    simp only [stepCoefficient,he,stepPoly,h,ite_true,ite_false,
      eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_C,Params.q,Insertion.L,U,
      pow_succ t (e+1)] <;> ring

private theorem stepPoly_ne {p : Params} (hz : p.z ≠ 0) (hg : p.g ≠ 0) (hpi : p.pi ≠ 0)
    {u : Fin m → ℂ} {v : ℂ} (hu : ∀ i, u i ≠ 0) (hv : v ≠ 0) (A : Fin m → ℕ) (e : ℕ) :
    stepPoly p A u v e ≠ 0 := by
  have he : Insertion.P {p with T := 1} A u (e+1) ≠ 0 := by
    simp only [Insertion.P,mul_one]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpi) (pow_ne_zero _ hz))
      (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    split
    · exact mul_ne_zero hg (hu i)
    exact one_ne_zero
  have hl : Insertion.L p v ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hz) hg) hv
  intro h
  have h0 := congrArg (eval (0:ℂ)) h
  by_cases hr : (r A (e+1)+1) % 2 = 1 <;> simp [stepPoly,hr,he,hl] at h0

private theorem coefficient_shift (p : Params) (u : Fin m → ℂ) (v : ℂ)
    (hpi : p.pi^2 = 1) (hA : ∀ i, A i ≤ e) :
    stepCoefficient p u v A (e+2) =
      stepCoefficient p u v A e * (p.q^(m+2)*p.T^2) := by
  have hg (k : ℕ) (hk : e ≤ k) : r A (k+2) = r A k := by
    have hr (i : Fin m) : (k+2-A i)%2 = (k-A i)%2 := by have := hA i; omega
    simp only [r,hr]
  rw [stepCoefficient,stepCoefficient,show e+2+1=e+1+2 by omega,
    hg (e+1) (by omega),hg (e+2) (by omega),
    P_add_two p u hpi (d := e+1) (fun i => (hA i).trans (by omega)),
    P_add_two p u hpi (d := e+2) (fun i => (hA i).trans (by omega))]
  ring

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [Finite (Level π 1)]
    {z : ℂ} {α : Fin m → O} {a : O}

def gunjiStep (hψ : ConductorZero π ψ) (ω : F → ℂ) (z : ℂ) (A : Fin m → ℕ)
    (α : Fin m → O) (a : O) (e : ℕ) (σ : ℂ) : ℂ :=
  stepCoefficient (seriesParams hψ ω z σ) (signs ω α) (ω (algebraMap O F (-a))) A e

theorem gunjiStep_add_two (hψ : ConductorZero π ψ) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hπ : ω (algebraMap O F π)^2 = 1) (hA : ∀ i, A i ≤ e)
    (α : Fin m → O) (a : O) (σ : ℂ) :
    gunjiStep hψ ω z A α a (e+2) σ = gunjiStep hψ ω z A α a e σ *
      ((Nat.card (Level π 1) : ℂ)^(m+2) / (gunjiX π σ)^2) := by
  have hsq : (seriesParams hψ ω z σ).pi ^ 2 = 1 := by simp [seriesParams,inv_pow,hπ]
  rw [gunjiStep,gunjiStep,coefficient_shift _ _ _ hsq hA]
  simp only [seriesParams,Params.q,hz,gunjiX,Complex.cpow_neg,inv_pow,div_eq_mul_inv]

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem gunjiStep_ne (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (e : ℕ) (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s, gunjiStep hψ ω z A α a e σ ≠ 0 := by
  let _ := Fintype.ofFinite (Level π 1)
  let p := seriesParams hψ ω z 0
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : z ≠ 0 := by intro h; exact hq (by rw [← hz,h]; norm_num)
  have hG : rankOneGauss hψ ω (-1) ≠ 0 := by
    have H := hω.gauss_sq hp hψ (isUnit_one (M := O)).neg
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at H
    exact mul_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero)) hq H.symm
  have hg : p.g ≠ 0 := div_ne_zero hG hz0
  have hpi : p.pi ≠ 0 := inv_ne_zero (hω.nonzero hψ.map_ne)
  have hu (i : Fin m) : signs ω α i ≠ 0 := hω.nonzero ((hα i).neg.map (algebraMap O F)).ne_zero
  have hv : ω (algebraMap O F (-a)) ≠ 0 := hω.nonzero (ha.neg.map (algebraMap O F)).ne_zero
  filter_upwards [polynomial_ne_zero_punctured hm (stepPoly_ne (p := p) hz0 hg hpi hu hv A e) s]
    with σ hσ
  let t := (Nat.card (Level π 1) : ℂ)^(-σ)
  change stepCoefficient {p with T := t} _ _ A e ≠ 0
  rw [stepPoly_eval]
  exact mul_ne_zero (pow_ne_zero _ (gunjiX_ne_zero π (-σ))) hσ

end RamifiedSiegelSeries.Local.Trivial

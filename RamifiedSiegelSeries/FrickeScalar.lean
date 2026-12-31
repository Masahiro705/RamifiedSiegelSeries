module

public import RamifiedSiegelSeries.FrickeFactors

/-!
# The scalar equations in q-Krawtchouk coordinates

All the identities in this file are simultaneous on punctured
neighborhoods. In particular, at a pole no value is assigned to a
quotient by taking the inverse of zero.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Polynomial Filter
open scoped Topology

variable {q : ℝ} {β u γ γ' : ℂ} {n : ℕ}

/-- Applying the two equations to the last Weyl section determines the
product of the two local coefficients without dividing by a series. -/
private theorem gamma_product (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (hi : Full.Regular q (u⁻¹*q/(q:ℂ)^n) n)
    {a b : CVec n} (ha : a (Fin.last n) = 1)
    (hf : ∀ c : CVec n, ∑ i, (rawMatrix q u β n *ᵥ c) i * b i = γ * ∑ j, c j * a j)
    (hb : ∀ c : CVec n, ∑ i, (rawMatrix q u⁻¹ β n *ᵥ c) i * a i = γ' * ∑ j, c j * b j) :
    γ * γ' = (β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n) := by
  let c : CVec n := Pi.single (Fin.last n) 1
  have h := hb (rawMatrix q u β n *ᵥ c)
  have e := raw_inversion hq hβ (inv_ne_zero hu) hi (by rw [inv_inv]; exact hr)
  rw [inv_inv] at e
  rw [mulVec_mulVec, e, smul_mulVec, one_mulVec, hf] at h
  have hc : ∑ j, c j * a j = 1 := by simp [c, Pi.single_apply,ite_mul,ha]
  simp only [Pi.smul_apply, smul_eq_mul,mul_assoc,← Finset.mul_sum,hc,mul_one] at h
  rw [mul_comm γ, mul_comm (β^n * fullLambdaZero _ _ _)]
  simpa only [mul_assoc] using h.symm

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O F] [MeasurableSpace F]

/-- The series on the j-th q-Krawtchouk eigenvector. -/
def krawtchoukSeries (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (β s : ℂ)
    (j : Fin (n+1)) : ℂ :=
  ∑ i, cFullCol (Nat.card (Level π 1) : ℝ) β n j.val i * siegelSeries π μ ψ T ω s i

/-- The matrix equation in terminating series, the scalar equation on
each eigenvector, and the product formula independent of the Fourier
index. All factors are generically nonzero. -/
def ScalarEquation (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (β : ℂ) : Prop :=
  let q : ℝ := Nat.card (Level π 1)
  ∃ γ : ℂ → ℂ, MeromorphicOn γ Set.univ ∧
    (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ h, PolarBound π h T →
      γ s = gammaIntegral π (h+1) μ ψ T (centered π ω n s)) ∧
    ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s,
      let u := spectralU π t
      (∀ c : CVec n, ∑ i, (rawMatrix q u β n *ᵥ c) i * siegelSeries π μ ψ T ω (-t) i =
        γ t * ∑ j, c j * siegelSeries π μ ψ T ω t j) ∧
      (∀ j : Fin (n+1), β^n * fullLambdaZero q u n * fullRatio q u n j.val *
        krawtchoukSeries π μ ψ T ω β (-t) j =
          γ t * krawtchoukSeries π μ ψ T ω β t j) ∧
      γ t * γ (-t) = (β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n) ∧
      γ t ≠ 0 ∧ fullLambdaZero q u n ≠ 0 ∧
      (∀ j : Fin (n+1), fullRatio q u n j.val ≠ 0) ∧
      (∀ j : Fin (n+1), β^n * fullEval q u n j.val ≠ 0)

variable {π : O} [Finite (Level π 1)] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    [MeasurableNeg F] [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ψ : AddChar F ℂ} {ω : F → ℂ} {T : Matrix (Fin n) (Fin n) O}

theorem siegel_scalar_of_entryTest
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (hn : 0 < n)
    (hψ : ConductorZero π ψ) (hT : (T+Tᵀ).det ≠ 0)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))
    (hTest : ∀ (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]),
      (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
        D.eval (spectralVar π s) * intertwiningMatrix π μ ω s i j = (P i j).eval (spectralVar π s)) →
        entryTest (Nat.card (Level π 1) : ℝ) β D P) :
    ScalarEquation π μ ψ T ω β := by
  let q : ℝ := Nat.card (Level π 1)
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < q := by unfold q; exact_mod_cast hm
  have hb : β ≠ 0 := by
    have h := div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero))
      (show (Nat.card (Level π 1) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    intro hz
    exact h (by rw [← hβ, hz]; norm_num)
  obtain ⟨D,P,hD,hP⟩ := intertwiningMatrix_rational hl hv hp ht hω hsq
  obtain ⟨M,hM,ha,_,hg⟩ := siegel_germ_equation hl hv hp ht hω hsq hn
  obtain ⟨_,γ,hγ,hint,hf⟩ := hg ψ hψ T hT
  have he := germ_raw_of_entryTest hq hp hD hP (hTest D P hP) hM ha
  have H (s : ℂ) : ∀ᶠ t in 𝓝[≠] s,
      Full.Regular q (spectralU π t*q/(q:ℂ)^n) n ∧
      (∀ c : CVec n, ∑ i, (rawMatrix q (spectralU π t) β n *ᵥ c) i *
        siegelSeries π μ ψ T ω (-t) i = γ t * ∑ j, c j * siegelSeries π μ ψ T ω t j) ∧
      fullLambdaZero q (spectralU π t) n ≠ 0 := by
    filter_upwards [hf s,he s,lambdaZero_spectralU_ne hm q n s] with t ht hte hl'
    rw [← hte.2]
    exact ⟨hte.1,ht,hl'⟩
  refine ⟨γ,hγ,hint,fun s => ?_⟩
  filter_upwards [H s,(tendsto_neg_punctured s).eventually (H (-s)),
    ratio_spectralU_ne hm q n s] with t h₁ h₂ hr
  obtain ⟨hreg,hfw,hz⟩ := h₁
  obtain ⟨hreg',hrv,hz'⟩ := h₂
  simp only [neg_neg,spectralU_neg] at hreg' hrv hz'
  have hu := spectralU_ne_zero π t
  have hc := gamma_product hq hb hu hreg hreg' (siegelSeries_last hl hv hp hψ hω T t) hfw hrv
  have hnt : γ t ≠ 0 := left_ne_zero_of_mul
    (hc.trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) hz) (mul_ne_zero (pow_ne_zero _ hb) hz')))
  refine ⟨hfw, ?_, hc, hnt, hz, fun j => (hr j).2, ?_⟩
  · intro j
    have hj := Nat.le_of_lt_succ j.isLt
    have e := hfw (cFullCol q β n j.val)
    rw [rawMatrix_eq hq hu hreg, fullM_eigen hq hu hreg β hj,
      fullEval_poch hq hu hj (hr j).1, ← mul_assoc] at e
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum] at e
    simpa only [krawtchoukSeries,q,mul_assoc] using e
  · intro j
    rw [fullEval_poch hq hu (Nat.le_of_lt_succ j.isLt) (hr j).1]
    exact mul_ne_zero (pow_ne_zero _ hb) (mul_ne_zero hz (hr j).2)

end RamifiedSiegelSeries.Local

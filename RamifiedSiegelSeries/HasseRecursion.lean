module

public import RamifiedSiegelSeries.HasseCoefficient
public import RamifiedSiegelSeries.GunjiRecursion

/-!
# Gunji's Hasse factors in the local Jacquet recursion

The ε in the odd-prime formula is normalized by the chosen additive
character. Our Fourier pairing has a minus sign, so ε = χ(−1) G/z,
where G is the Gauss sum at +1. We assume ω(π)=1 and permit arbitrary
multiplicity of the largest elementary divisor.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Hasse Matrix MeasureTheory Filter
open scoped Topology

variable {m e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    [Finite (Level π 1)] {ω : F → ℂ} {ψ : AddChar F ℂ} {z : ℂ}

def hasseEpsilon (hψ : ConductorZero π ψ) (ω : F → ℂ) (z : ℂ) : ℂ :=
  let _ := Fintype.ofFinite (Level π 1)
  rankOneGauss hψ ω (-1) / z * ω (-1)

def hasseStep (hψ : ConductorZero π ψ) (ω : F → ℂ) (z : ℂ)
    (A : Fin m → ℕ) (α : Fin m → O) (a : O) (e : ℕ) (σ : ℂ) : ℂ :=
  Hasse.formula (ω (-1)) (hasseEpsilon hψ ω z) z
    (z^(m+1) * (Nat.card (Level π 1) : ℂ)^(-σ)) A
    (fun i => ω (algebraMap O F (α i))) e (ω (algebraMap O F a))

def hasseDenominator (π : O) [Finite (Level π 1)] (ω : F → ℂ) (z : ℂ)
    (A : Fin m → ℕ) (α : Fin m → O) (a : O) (e : ℕ) (σ : ℂ) : ℂ :=
  Hasse.denominator (ω (-1)) z
    (z^(m+1) * (Nat.card (Level π 1) : ℂ)^(-σ)) A
    (fun i => ω (algebraMap O F (α i))) e (ω (algebraMap O F a))

variable [IsDomain O] [IsDiscreteValuationRing O]
    {A : Fin m → ℕ} {α : Fin m → O} {a : O}
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hω : TameQuadratic π ω)
    (hz : z^2 = (Nat.card (Level π 1) : ℂ)) (hπ : ω (algebraMap O F π) = 1)
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)

include hp hψ hω hz in
theorem hasseEpsilon_sq : hasseEpsilon hψ ω z ^ 2 = ω (-1) := by
  let _ := Fintype.ofFinite (Level π 1)
  have hk : ω (-1)^2 = 1 := by simpa using hω.2.2.1 _ (isUnit_one (M := O)).neg
  have hz0 : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hasseEpsilon,mul_pow,hk,mul_one,div_pow,hω.gauss_sq hp hψ (isUnit_one (M := O)).neg,
    hz,mul_div_cancel_right₀ _ hz0]

include hp hψ hω hz hπ hα ha hA

/-- The coefficient of the stabilized local integral, including the
denominator-cleared statement at all complex arguments. -/
theorem gunjiStep_hasse_mul (σ : ℂ) :
    gunjiStep hψ ω z A α a e σ * hasseDenominator π ω z A α a e σ =
      Hasse.numerator (ω (-1)) (hasseEpsilon hψ ω z) z
        (z^(m+1) * (Nat.card (Level π 1) : ℂ)^(-σ)) A
        (fun i => ω (algebraMap O F (α i))) e (ω (algebraMap O F a)) := by
  let p := seriesParams hψ ω z σ
  have hz0 : p.z ≠ 0 := by
    change z ≠ 0
    intro h
    exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card (Level π 1) : ℂ) ≠ 0)
      (by rw [← hz,h]; norm_num)
  have hp' : p.pi=1 := by simp [p,seriesParams,hπ]
  have hk : ω (-1)^2 = 1 := by simpa using hω.2.2.1 _ (isUnit_one (M := O)).neg
  have hsign (t : O) :
      p.g * ω (algebraMap O F (-t)) = hasseEpsilon hψ ω z * ω (algebraMap O F t) := by
    rw [map_neg,← neg_one_mul (algebraMap O F t),hω.1,← mul_assoc]
    rfl
  exact Hasse.coefficient_mul p hp' hz0 (gunjiX_ne_zero π (-σ)) hk
    (hasseEpsilon_sq hp hψ hω hz) hA
    (fun i => hω.2.2.1 _ (hα i)) (hω.2.2.1 _ ha) (fun i => hsign (α i)) (hsign a)

theorem gunjiStep_hasse {σ : ℂ} (hd : hasseDenominator π ω z A α a e σ ≠ 0) :
    gunjiStep hψ ω z A α a e σ = hasseStep hψ ω z A α a e σ :=
  (eq_div_iff hd).mpr (gunjiStep_hasse_mul hp hψ hω hz hπ hα ha hA σ)

omit hψ hω hz hπ hα ha hA in
theorem hasseDenominator_ne (ω : F → ℂ) (z : ℂ) (A : Fin m → ℕ)
    (α : Fin m → O) (a : O) (e : ℕ) (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s, hasseDenominator π ω z A α a e σ ≠ 0 := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have h (b : ℂ) : ∀ᶠ σ in 𝓝[≠] s, 1-b*((Nat.card (Level π 1) : ℂ)^(-σ)) ≠ 0 := by
    let D := (1:Polynomial ℂ) - Polynomial.C b * Polynomial.X
    have hd : D ≠ 0 := by
      intro he
      simpa [D] using congrArg (Polynomial.eval (0:ℂ)) he
    simpa [D] using polynomial_ne_zero_punctured hm hd s
  unfold hasseDenominator denominator
  split <;> simp only [← mul_assoc] <;> apply h

variable [IsFractionRing O F] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} [μ.IsAddLeftInvariant]
    {ν : Measure (Sym2 (Fin m) → F)} [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (ht : IsUnit (2:O))

include hl hv hl' hv' ht in
theorem siegel_two_step_hasse (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s, ∀ i : Fin (m+1),
      uncenteredSeries π μ ψ (raiseForm π A α a (e+2)) ω σ i.castSucc -
        uncenteredSeries π μ ψ (raiseForm π A α a e) ω σ i.castSucc =
      hasseStep hψ ω z A α a e σ *
        uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) ω σ i := by
  filter_upwards [hasseDenominator_ne hp ω z A α a e s] with t hd
  intro i
  rw [← gunjiStep_hasse hp hψ hω hz hπ hα ha hA hd]
  exact siegel_two_step hp ht hψ hω hz hα ha hl hv hl' hv' (by rw [hπ,one_pow]) hA t i

variable [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)

include hl hv hl' hv' ht hsq in
/-- The characteristic descent with the Hasse coefficient, both parity
cases and both endpoint indices. -/
theorem characteristic_recursion_hasse (s : ℂ) :
    let q : ℂ := Nat.card (Level π 1)
    let S := characteristicSeries π μ ψ (raiseForm π A α a e) ω
    let L := characteristicSeries π ν ψ (diagonal (diagonalData π A α)) ω
    ∀ᶠ σ in 𝓝[≠] s,
      let X := gunjiX π σ
      X^2 ≠ q^(m+2) ∧ hasseDenominator π ω z A α a e σ ≠ 0 ∧
      ∀ i : Fin (m+2), S σ i =
        ((X^2-q^(i.val+1)) * Fin.cases 0 (L (σ-1)) i -
          X^2 * hasseStep hψ ω z A α a e σ * Fin.lastCases 0 (L σ) i) / (X^2-q^(m+2)) := by
  intro q S L
  obtain ⟨β,hβ⟩ := exists_beta (ω (-1)/(Nat.card (Level π 1) : ℂ))
  filter_upwards [hasseDenominator_ne hp ω z A α a e s,
    characteristic_recursion hl hv hl' hv' hp ht hψ hω hz hα ha hA hsq hβ s] with t hd hr
  rw [← gunjiStep_hasse hp hψ hω hz hπ hα ha hA hd]
  exact ⟨hr.1,hd,hr.2⟩

end RamifiedSiegelSeries.Local

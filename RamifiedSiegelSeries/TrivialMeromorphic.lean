module

public import RamifiedSiegelSeries.TrivialPolynomial
public import RamifiedSiegelSeries.MatrixLimitEdge
public import RamifiedSiegelSeries.MatrixLimitMeromorphic

/-!
# Meromorphic functional equation for the trivial character

A common polynomial denominator and polynomial matrix work for every
Fourier index and character of conductor zero. Clearing the denominators
gives the identity at every value of the centered complex parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Polynomial MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F]
    {μ : Measure (Sym2 (Fin n) → F)}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π)

include hl hv hp

theorem intertwiningMatrix_edge (s : ℂ) :
    intertwiningMatrix π μ 1 s (0 : Fin (n+1)) (Fin.last n) = 1 := by
  have he := sectionAt_last F hp n s
  change intertwiner μ (sectionAt π 1 s (Fin.last n))
    ((weyl O (0 : Fin (n+1))).map (algebraMap O F)) = 1
  rw [he, weyl_map, weyl_zero, intertwiner]
  have hi : intertwiningKernel (longSection O (centered π 1 n s)) (1 : Block n F) =
      (haarLattice O F n).indicator (fun _ => (1 : ℂ)) := by
    funext y
    rw [intertwiningKernel, Matrix.mul_one, longSection_bigCell O
      (show centered π 1 n s 1 = 1 from one F hp n s), Equiv.apply_symm_apply]
    rfl
  rw [hi, integral_indicator hl, setIntegral_const, measureReal_def, hv,
    ENNReal.toReal_one, one_smul]

theorem polynomialMatrix_edge {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * intertwiningMatrix π μ 1 s i j =
        (P i j).eval ((Nat.card (Level π 1) : ℂ) ^ (-s))) :
    P 0 (Fin.last n) = D := by
  have hq := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  apply polynomial_eq_of_halfplane hq n
  intro s hs
  rw [← hM s hs, intertwiningMatrix_edge hl hv hp, mul_one]

variable {ψ : AddChar F ℂ} {T : Matrix (Fin n) (Fin n) O} {h : ℕ}
    [MeasurableAdd₂ F] [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    [μ.IsAddLeftInvariant]
    (ht : IsUnit (2:O)) (hn : 0 < n)
include ht hn

theorem polynomial_functional_equation (hψ : ConductorZero π ψ) (hb : PolarBound π h T)
    {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * intertwiningMatrix π μ 1 s i j =
        (P i j).eval ((Nat.card (Level π 1) : ℂ) ^ (-s))) :
    PolynomialEquation π μ ψ T 1 h D P := by
  obtain ⟨ν,hν,hν',hν''⟩ := exists_scalar_measure hp hn hl hv
  have hq := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  let z (s : ℂ) := (Nat.card (Level π 1) : ℂ)^(-s)
  have hz (s : ℂ) : z s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  let d := (h+1)*n
  choose S hd ho hS using siegelSeries_polynomial hl hv hp ht hψ hb
  have hs (i : Fin (n+1)) : (S i).natDegree ≤ d :=
    (hd i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hrow (s : ℂ) (j : Fin (n+1)) :
      (reflectedRow d S P j).eval (z s) =
        z s ^ d * ∑ i, (P i j).eval (z s) * siegelSeries π μ ψ T 1 (-s) i := by
    rw [reflectedRow_eval (hz s) hs]
    simp_rw [hS, z, Complex.cpow_neg]
  have hhalf (s : ℂ) (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) (j : Fin (n+1)) :
      (reflectedRow d S P j).eval (z s) =
        z s ^ d * D.eval (z s) * localCoefficient π μ ψ T 1 s * siegelSeries π μ ψ T 1 s j := by
    have H := functional_equation hl hv hp ht hψ hr ν (hb.det_ne_zero hp.ne_zero) j
    rw [hrow, mul_assoc, mul_assoc, ← H]
    apply congrArg (z s ^ d * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hM s hr]
  let G := reflectedRow d S P (Fin.last n)
  have hG (s : ℂ) (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
      z s ^ d * D.eval (z s) * localCoefficient π μ ψ T 1 s = G.eval (z s) := by
    rw [show G = _ from rfl, hhalf s hr, siegelSeries_last hl hv hp hψ, mul_one]
  have he (j : Fin (n+1)) : reflectedRow d S P j = G * S j := by
    apply polynomial_eq_of_halfplane hq n
    intro s hr
    rw [hhalf s hr, hG s hr, hS j, eval_mul]
  refine ⟨S,G,fun i => ⟨hd i,ho i⟩,fun s i => hS i s,?_,hG,he,?_⟩
  · apply polynomial_eq_of_halfplane hq n
    intro s _
    rw [← hS, siegelSeries_last hl hv hp hψ, eval_one]
  · intro s j
    rw [← hrow s j, he, eval_mul, hS]

/-- One and the same nonzero denominator and polynomial matrix work
simultaneously for all Fourier coefficients and additive characters. -/
theorem siegel_functional_equation :
    ∃ (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]),
      D ≠ 0 ∧ P 0 (Fin.last n) = D ∧
      (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
        D.eval (spectralVar π s) * intertwiningMatrix π μ 1 s i j =
          (P i j).eval (spectralVar π s)) ∧
      ∀ ψ : AddChar F ℂ, ConductorZero π ψ →
        ∀ (T : Matrix (Fin n) (Fin n) O) (h : ℕ), PolarBound π h T →
          PolynomialEquation π μ ψ T 1 h D P ∧ MeromorphicEquation π μ ψ T 1 D := by
  obtain ⟨D,P,hD,hM⟩ := intertwiningMatrix_rational hl hv hp ht
  refine ⟨D,P,hD,polynomialMatrix_edge hl hv hp hM,hM,fun ψ hψ T h hb => ?_⟩
  have H := polynomial_functional_equation hl hv hp ht hn hψ hb hM
  exact ⟨H,meromorphic_functional_equation hp hD hM H⟩

/-- The nondegenerate case has no cutoff hypothesis. -/
theorem siegel_meromorphic_equation (hψ : ConductorZero π ψ) (hT : (T+Tᵀ).det ≠ 0) :
    ∃ D : ℂ[X], D ≠ 0 ∧ MeromorphicEquation π μ ψ T 1 D := by
  obtain ⟨h,hb⟩ := exists_polarBound hp hT
  obtain ⟨D,_,hD,_,_,H⟩ := siegel_functional_equation hl hv hp ht hn
  exact ⟨D,hD,(H ψ hψ T h hb).2⟩

end RamifiedSiegelSeries.Local.Trivial

module

public import RamifiedSiegelSeries.MatrixLimitReflection
public import RamifiedSiegelSeries.SeriesPolynomialLast
public import RamifiedSiegelSeries.CenteredEquation
public import RamifiedSiegelSeries.HaarAuxiliary

/-!
# Polynomial functional equation for the centered series

The common denominator D and numerators P of the intertwining matrix
give the local coefficient with denominator X^d D. The numerator G is
the last column paired with the reflected series. The polynomial
identity and its specialization hold without excluding any complex s.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial MeasureTheory Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n h : ℕ}

theorem PolarBound.det_ne_zero [IsDomain O] {T : Matrix (Fin n) (Fin n) O}
    (hb : PolarBound π h T) (hp : π ≠ 0) : (T+Tᵀ).det ≠ 0 := by
  obtain ⟨Y,hY⟩ := PolarBound.iff_matrix.mp hb
  have he := congrArg Matrix.det hY
  rw [det_mul, det_smul, det_one, mul_one] at he
  exact left_ne_zero_of_mul (he.trans_ne (pow_ne_zero _ (pow_ne_zero _ hp)))

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] [MeasurableSpace F]
    {μ : Measure (Sym2 (Fin n) → F)} {ψ : AddChar F ℂ} {ω : F → ℂ}
    {T : Matrix (Fin n) (Fin n) O}

/-- Denominator-free identities. In the second identity the coefficient
G is the numerator for X^d D times the original local coefficient. -/
def PolynomialEquation (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ)
    (h : ℕ) (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]) : Prop :=
  ∃ (S : Fin (n+1) → ℂ[X]) (G : ℂ[X]),
    (∀ i, (S i).natDegree ≤ (h+1) * (n-i.val) ∧ X^(n-i.val) ∣ S i) ∧
    (∀ s i, siegelSeries π μ ψ T ω s i = (S i).eval ((Nat.card (Level π 1) : ℂ)^(-s))) ∧
    S (Fin.last n) = 1 ∧
    (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      ((Nat.card (Level π 1) : ℂ)^(-s))^((h+1)*n) *
        D.eval ((Nat.card (Level π 1) : ℂ)^(-s)) * localCoefficient π μ ψ T ω s =
        G.eval ((Nat.card (Level π 1) : ℂ)^(-s))) ∧
    (∀ j, (∑ i, P i j * reflect ((h+1)*n) (S i)) = G * S j) ∧
    (∀ (s : ℂ) j, ((Nat.card (Level π 1) : ℂ)^(-s))^((h+1)*n) *
      (∑ i, (P i j).eval ((Nat.card (Level π 1) : ℂ)^(-s)) * siegelSeries π μ ψ T ω (-s) i) =
      G.eval ((Nat.card (Level π 1) : ℂ)^(-s)) * siegelSeries π μ ψ T ω s j)

variable [Finite (Level π 1)]

theorem siegelSeries_last (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (T : Matrix (Fin n) (Fin n) O) (s : ℂ) :
    siegelSeries π μ ψ T ω s (Fin.last n) = 1 :=
  stableSeries_last hl hv hp hψ (hω.inducing_tame hp (inverseNorm_spec F hp) n s)
    (sectionAt_standard hp hω s (Fin.last n)) T

variable [MeasurableAdd₂ F] [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    [μ.IsAddLeftInvariant]

theorem polynomial_functional_equation
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hn : 0 < n) (hb : PolarBound π h T)
    {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * intertwiningMatrix π μ ω s i j =
        (P i j).eval ((Nat.card (Level π 1) : ℂ) ^ (-s))) :
    PolynomialEquation π μ ψ T ω h D P := by
  obtain ⟨ν,hν,hν',hν''⟩ := exists_scalar_measure hp hn hl hv
  have hq := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  let z (s : ℂ) := (Nat.card (Level π 1) : ℂ)^(-s)
  have hz (s : ℂ) : z s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  let d := (h+1)*n
  choose S hd ho hS using siegelSeries_polynomial hl hv hp ht hψ hb hω
  have hs (i : Fin (n+1)) : (S i).natDegree ≤ d :=
    (hd i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hrow (s : ℂ) (j : Fin (n+1)) :
      (reflectedRow d S P j).eval (z s) =
        z s ^ d * ∑ i, (P i j).eval (z s) * siegelSeries π μ ψ T ω (-s) i := by
    rw [reflectedRow_eval (hz s) hs]
    simp_rw [hS, z, Complex.cpow_neg]
  have hhalf (s : ℂ) (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) (j : Fin (n+1)) :
      (reflectedRow d S P j).eval (z s) =
        z s ^ d * D.eval (z s) * localCoefficient π μ ψ T ω s * siegelSeries π μ ψ T ω s j := by
    have H := functional_equation hl hv hp ht hψ hω hsq hr ν (hb.det_ne_zero hp.ne_zero) j
    rw [hrow, mul_assoc, mul_assoc, ← H]
    apply congrArg (z s ^ d * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hM s hr]
  let G := reflectedRow d S P (Fin.last n)
  have hG (s : ℂ) (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
      z s ^ d * D.eval (z s) * localCoefficient π μ ψ T ω s = G.eval (z s) := by
    rw [show G = _ from rfl, hhalf s hr, siegelSeries_last hl hv hp hψ hω, mul_one]
  have he (j : Fin (n+1)) : reflectedRow d S P j = G * S j := by
    apply polynomial_eq_of_halfplane hq n
    intro s hr
    rw [hhalf s hr, hG s hr, hS j, eval_mul]
  refine ⟨S,G,fun i => ⟨hd i,ho i⟩,fun s i => hS i s,?_,hG,he,?_⟩
  · apply polynomial_eq_of_halfplane hq n
    intro s _
    rw [← hS, siegelSeries_last hl hv hp hψ hω, eval_one]
  · intro s j
    rw [← hrow s j, he, eval_mul, hS]

end RamifiedSiegelSeries.Local

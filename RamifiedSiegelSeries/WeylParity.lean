module

public import RamifiedSiegelSeries.WeylScale
public import RamifiedSiegelSeries.MatrixLimitReflection

/-! # Parity of the intertwining matrix

An odd exponent in the product of the three unit characters forces
the integral to vanish. This support condition persists in every
matrix of polynomial numerators representing those integrals.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix Polynomial

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {n : ℕ} {π : O} {ω : F → ℂ} {s : ℂ} [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O F] [Finite (Level π 1)]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hω : TameQuadratic π ω)

include hl hv hp hω

theorem intertwiningMatrix_support (s : ℂ) (i j : Fin (n+1))
    (hne : (i.val+j.val)%2 ≠ n%2) : intertwiningMatrix π μ ω s i j = 0 := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  have hχ := hω.inducing_tame hp (inverseNorm_spec F hp) n s
  obtain ⟨u,hu⟩ := hχ.nontrivial
  have hu' : centered π ω n s (algebraMap O F (u:O))^(n+i.val+j.val) ≠ 1 := by
    have ho : n + i.val + j.val = 2*((n+i.val+j.val)/2) + 1 := by omega
    rw [ho, pow_succ, pow_mul, centered, hχ.2.2.1 _ u.isUnit, one_pow, one_mul]
    exact hu
  exact unit_twist_vanish hl hv u hu'
    (intertwiningKernel (sectionAt π ω s j) ((weyl O i).map (algebraMap O F)))
    (fun y => (sectionAt_standard hp hω s j).scale_weyl hχ u i ((symEntryEquiv n F).symm y))

theorem intertwiningPolynomial_support
    {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * intertwiningMatrix π μ ω s i j =
        (P i j).eval ((Nat.card (Level π 1) : ℂ) ^ (-s)))
    (i j : Fin (n+1)) (hne : (i.val+j.val)%2 ≠ n%2) : P i j = 0 := by
  have hq := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  apply polynomial_eq_of_halfplane hq n
  intro s hs
  rw [← hM s hs i j, intertwiningMatrix_support hl hv hp hω s i j hne, mul_zero, eval_zero]

end RamifiedSiegelSeries.Local

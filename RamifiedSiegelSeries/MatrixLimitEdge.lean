module

public import RamifiedSiegelSeries.WeylRankOne
public import RamifiedSiegelSeries.MatrixLimitReflection

/-!
# Normalization of the intertwining matrix

The long Weyl section has compact support on the open cell, where it is
the indicator of the integral lattice. Thus the upper-right entry of
the intertwiner equals one even outside the region of absolute convergence
for its other entries. After clearing denominators this entry is exactly
the common denominator.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Polynomial

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F]
    {μ : Measure (Sym2 (Fin n) → F)} {ω : F → ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hω : TameQuadratic π ω)

include hl hv hp hω

theorem intertwiningMatrix_edge (s : ℂ) :
    intertwiningMatrix π μ ω s (0 : Fin (n+1)) (Fin.last n) = 1 := by
  have h := hω.inducing_tame hp (inverseNorm_spec F hp) n s
  have he := (sectionAt_standard hp hω s (Fin.last n)).unique
    (longSection_standard n hp.not_isUnit h.unitParameter h.2.1 h.2.2.1)
  change intertwiner μ (sectionAt π ω s (Fin.last n))
    ((weyl O (0 : Fin (n+1))).map (algebraMap O F)) = 1
  rw [he, weyl_map, weyl_zero, intertwiner]
  have hi : intertwiningKernel (longSection O (centered π ω n s)) (1 : Block n F) =
      (haarLattice O F n).indicator (fun _ => (1 : ℂ)) := by
    funext y
    rw [intertwiningKernel, Matrix.mul_one, longSection_bigCell O
      (show centered π ω n s 1 = 1 from h.one), Equiv.apply_symm_apply]
    rfl
  rw [hi, integral_indicator hl, setIntegral_const, measureReal_def, hv,
    ENNReal.toReal_one, one_smul]

theorem polynomialMatrix_edge {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * intertwiningMatrix π μ ω s i j =
        (P i j).eval ((Nat.card (Level π 1) : ℂ) ^ (-s))) :
    P 0 (Fin.last n) = D := by
  have hq := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  apply polynomial_eq_of_halfplane hq n
  intro s hs
  rw [← hM s hs, intertwiningMatrix_edge hl hv hp hω, mul_one]

end RamifiedSiegelSeries.Local

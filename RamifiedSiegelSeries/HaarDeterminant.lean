module

public import RamifiedSiegelSeries.HaarScalar
public import RamifiedSiegelSeries.HaarSpecial

/-!
# The exact Jacobian of a symmetric congruence

The matrices g^n and (det g) I have the same determinant and hence
the same positive Jacobian. Comparing their values accounts for the
exponent n+1, including in residue characteristic two.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]
    {g h : Matrix (Fin n) (Fin n) F} {π : O} {m : F → ℝ}

theorem congJac_eq_of_det_eq (hv : μ (haarLattice O F n) = 1) (hg : IsUnit g)
    (he : g.det = h.det) : congJac O μ g = congJac O μ h := by
  have hu := (isUnit_iff_isUnit_det _).mp hg
  have hd : (g⁻¹ * h).det = 1 := by
    rw [det_mul, ← he, det_nonsing_inv_mul_det _ hu]
  have hz : IsUnit (g⁻¹ * h) := (isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)
  have hJ : congJac O μ (g⁻¹ * h) = 1 := congJac_special hv ⟨_,hd⟩
  have H := congJac_mul hv hg hz
  rwa [← Matrix.mul_assoc, mul_nonsing_inv g hu, Matrix.one_mul, hJ, mul_one, eq_comm] at H

theorem congJac_scalar_compare (hv : μ (haarLattice O F n) = 1) (hg : IsUnit g) :
    congJac O μ g ^ n = congJac O μ (scalar (Fin n) g.det) := by
  rw [← congJac_pow hv hg]
  apply congJac_eq_of_det_eq hv (hg.pow n)
  rw [det_pow, scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] [Finite (Level π 1)]

theorem congJac_det (hp : Irreducible π) (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hm : InverseNorm π m) (hg : IsUnit g) :
    congJac O μ g = m g.det ^ (n+1) := by
  by_cases hn : n = 0
  · subst n
    rw [det_fin_zero, hm.one, one_pow]
    exact congJac_special hv ⟨_, det_fin_zero⟩
  have hu := ((isUnit_iff_isUnit_det _).mp hg).ne_zero
  apply (pow_left_inj₀ (congJac_nonneg _ _ _) (pow_nonneg (hm.pos hp hu).le _) hn).mp
  rw [congJac_scalar_compare hv hg, congJac_scalar hp hl hv hm hu, ← pow_mul, Nat.mul_comm n]

/-- Change of variables in the additive Haar integral on symmetric matrices. -/
theorem integral_symmetric_congruence (hp : Irreducible π) (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hm : InverseNorm π m) (hg : IsUnit g)
    (f : (Sym2 (Fin n) → F) → ℂ) :
    (∫ x, f (congruenceCoords g x) ∂μ) = (m g.det : ℂ)^(n+1) * ∫ x, f x ∂μ := by
  rw [integral_congruenceCoords hv hg, congJac_det hp hl hv hm hg, Complex.real_smul,
    Complex.ofReal_pow]

end RamifiedSiegelSeries.Local

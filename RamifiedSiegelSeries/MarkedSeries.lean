module

public import RamifiedSiegelSeries.Marked

/-! # The marked coefficient in the uncentered series

The change of variable rescales each coefficient by a power of a nonzero
constant. In particular a marked coefficient vanishes exactly when its
counterpart in the uncentered polynomial vanishes.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Sharp
open Matrix Finset Polynomial MeasureTheory
open scoped Classical

theorem coeff_rescale (P : ℂ[X]) (w : ℂ) (D : ℕ) :
    (P.comp (C w * X)).coeff D = P.coeff D * w ^ D := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [add_comp, coeff_add, ihP, ihQ, coeff_add, add_mul]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

variable {n h D : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)]
    {A : Fin n → ℕ} {α : Fin n → O} {t : Fin (n+1)} {x : ℂ}

theorem marked_series [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h)
    (H : Marked hψ ω A α h t D x) :
    ∃ P : ℂ[X], P.natDegree ≤ D ∧ (P.coeff D = 0 ↔ x = 0) ∧
      ∀ σ : ℂ, uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
        P.eval ((Nat.card (Level π 1) : ℂ) ^ (-σ)) := by
  obtain ⟨P,hd,hc,heval⟩ := H
  let w := (ω (algebraMap O F π))⁻¹
  have hw : w ≠ 0 := by
    apply inv_ne_zero
    intro eq
    have h' := hω.1 (algebraMap O F π) (algebraMap O F π)⁻¹
    rw [mul_inv_cancel₀ hψ.map_ne,hω.one,eq,zero_mul] at h'
    exact one_ne_zero h'
  have he : (P.comp (C w * X)).natDegree = P.natDegree := by
    rw [natDegree_comp,natDegree_C_mul hw,natDegree_X,mul_one]
  refine ⟨P.comp (C w * X),he.trans_le hd,?_,fun σ => ?_⟩
  · rw [coeff_rescale, hc, mul_eq_zero, or_iff_left (pow_ne_zero _ hw)]
  have hb : PolarBound π h (diagonal (diagonalData π A α)) :=
    PolarBound.diag_of_dvd ht (fun i =>
      (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hm i)) _))
  have hr := inverseNorm_spec F hp
  have hs := heval _ _ (hω.inducing_tame hp hr n (center n σ))
    (fun _ ha => inducing_unit hr n (center n σ) ha) (sectionAt_standard hp hω (center n σ) t)
  have hft : @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1)) =
      (inferInstance : Fintype (Level π (h+1))) := Subsingleton.elim _ _
  rw [uncenteredSeries,siegelSeries_eq_periodSum hl hv hp ht hω hψ hb,hft,hs,eval_comp,
    eval_mul,eval_C,eval_X]
  congr 1
  change (centered π ω n (center n σ) (algebraMap O F π))⁻¹ = _
  rw [centered_shift _ _ _ hψ.map_ne,hr.2.2,Complex.ofReal_natCast,mul_inv,Complex.cpow_neg]

end RamifiedSiegelSeries.Local.Sharp

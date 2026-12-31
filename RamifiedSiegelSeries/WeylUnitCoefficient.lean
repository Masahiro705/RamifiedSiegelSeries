module

public import RamifiedSiegelSeries.WeylUnitSeries

/-! # Similitudes of the transformed Fourier integral -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ ω : F → ℂ} {n h : ℕ} {j : Fin (n+1)} {f : Block n F → ℂ}
    {ψ : AddChar F ℂ} {T : Matrix (Fin n) (Fin n) O}

theorem similitude_product (v : Fˣ) (Y X : Sym n F) :
    similitude v (bigCell Y * bigCell X) =
      bigCell ⟨(↑v⁻¹:F) • Y.val,Y.property.smul _⟩ *
        bigCell ⟨(v:F) • X.val,X.property.smul _⟩ := by
  simp [bigCell, fromBlocks_multiply, similitude_blocks, smul_smul]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π)

include hl hv hp

theorem StandardSection.intertwiner_unit [MeasurableMul F]
    (hf : StandardSection π χ j f) (hχ : TameQuadratic π χ) (u : Oˣ) (X : Sym n F) :
    intertwiner μ f (bigCell ⟨algebraMap O F (u:O) • X.val,X.property.smul _⟩) =
      χ (algebraMap O F (u:O))^j.val * intertwiner μ f (bigCell X) := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  unfold intertwiner
  conv_lhs =>
    rw [← map_unit_dilate hl hv u⁻¹, integral_map_equiv]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he := hf.similitude_apply hχ u (bigCell ((symEntryEquiv n F).symm y) * bigCell X)
  rw [similitude_product] at he
  exact he

theorem localCoefficient_unit [MeasurableMul₂ F] [MeasurableNeg F]
    (hψ : ConductorZero π ψ) (hb : PolarBound π h T)
    (hω : TameQuadratic π ω) (u : Oˣ) (s : ℂ) :
    localCoefficient π μ ψ ((u:O) • T) ω s =
      ω (algebraMap O F (u:O))^n * localCoefficient π μ ψ T ω s := by
  have hm := inverseNorm_spec F hp
  have H := hω.inducing_tame hp hm n s
  have hf : StandardSection π (centered π ω n s) (Fin.last n) (longSection O (centered π ω n s)) :=
    longSection_standard n hp.not_isUnit H.unitParameter H.2.1 H.2.2.1
  refine CellLaws.stableSeries_unit hl hv hp hψ hb
    (intertwiner_cellLaws hl hv hp hf.1.toSiegel) u ?_ ?_
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hω.2.2.1 _ u.isUnit, one_pow]
  intro X
  rw [hf.intertwiner_unit hl hv hp H, Fin.val_last, centered, inducing_unit hm n s u.isUnit]

end RamifiedSiegelSeries.Local

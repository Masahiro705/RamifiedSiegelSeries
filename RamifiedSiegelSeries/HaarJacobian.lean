module

public import RamifiedSiegelSeries.HaarCongruence

/-!
# The congruence Jacobian as a multiplicative function

We use the factor for pushforward, so expansion of the independent
entries decreases this Jacobian. Haar uniqueness gives multiplicativity
without a choice of basis or of a Haar measure on the coefficient field.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open Matrix MeasureTheory
open scoped ENNReal

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]

theorem congruenceCoords_mul (g h : Matrix (Fin n) (Fin n) F) :
    congruenceCoords (g*h) = (congruenceCoords g) ∘ (congruenceCoords h) := by
  ext p q
  induction q using Sym2.inductionOn with
  | mk i j =>
    rw [Function.comp_apply, congruenceCoords_apply, congruenceCoords_apply]
    simp only [congruenceCoords, Equiv.symm_apply_apply, congruence, transpose_mul, Matrix.mul_assoc]

theorem congruenceCoords_one :
    congruenceCoords (1 : Matrix (Fin n) (Fin n) F) = id := by
  ext p q
  induction q using Sym2.inductionOn with
  | mk i j =>
    rw [congruenceCoords_apply, Matrix.one_mul, transpose_one, Matrix.mul_one]
    rfl

variable [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}
    {g h : Matrix (Fin n) (Fin n) F}

/-- Haar pushforward factor for `Y ↦ g Y gᵀ`, evaluated on the lattice. -/
def congJac (O : Type*) [CommRing O] [Algebra O F]
    (μ : Measure (Sym2 (Fin n) → F)) (g : Matrix (Fin n) (Fin n) F) : ℝ :=
  (μ.map (congruenceCoords g)).real (haarLattice O F n)

theorem congJac_nonneg (O : Type*) [CommRing O] [Algebra O F]
    (μ : Measure (Sym2 (Fin n) → F)) (g : Matrix (Fin n) (Fin n) F) :
    0 ≤ congJac O μ g := ENNReal.toReal_nonneg

theorem congJac_one (hv : μ (haarLattice O F n) = 1) :
    congJac O μ 1 = 1 := by
  rw [congJac, congruenceCoords_one, Measure.map_id, Measure.real, hv, ENNReal.toReal_one]

variable [MeasurableAdd₂ F] [MeasurableMul F] [μ.IsAddLeftInvariant] [SigmaFinite μ]

theorem map_congruenceCoords (hv : μ (haarLattice O F n) = 1) (hg : IsUnit g) :
    μ.map (congruenceCoords g) = μ.map (congruenceCoords g) (haarLattice O F n) • μ := by
  have : MeasurableNeg F := ⟨by simpa using (measurable_id.const_mul (-1 : F))⟩
  let L : (Sym2 (Fin n) → F) →ₙ+ (Sym2 (Fin n) → F) :=
    ⟨congruenceCoords g, congruenceCoords_add g⟩
  have : SigmaFinite (μ.map (congruenceCoords g)) := (congruenceMeasurableEquiv hg).sigmaFinite_map
  have : (μ.map (congruenceCoords g)).IsAddLeftInvariant :=
    isAddLeftInvariant_map (μ := μ) L (measurable_congruenceCoords g)
      (congruenceMeasurableEquiv hg).surjective
  have hm := measure_eq_sub_vadd (μ.map (congruenceCoords g)) μ
    (hv.trans_ne one_ne_zero) (hv.trans_ne ENNReal.one_ne_top)
  rwa [hv, div_one] at hm

theorem integral_congruenceCoords (hv : μ (haarLattice O F n) = 1) (hg : IsUnit g)
    (f : (Sym2 (Fin n) → F) → ℂ) :
    (∫ x, f (congruenceCoords g x) ∂μ) = congJac O μ g • ∫ x, f x ∂μ := by
  change (∫ x, f (congruenceMeasurableEquiv hg x) ∂μ) = _
  rw [← integral_map_equiv]
  change (∫ x, f x ∂μ.map (congruenceCoords g)) = _
  rw [map_congruenceCoords hv hg, integral_smul_measure]
  rfl

theorem congJac_mul (hv : μ (haarLattice O F n) = 1) (_hg : IsUnit g) (hh : IsUnit h) :
    congJac O μ (g*h) = congJac O μ g * congJac O μ h := by
  unfold congJac Measure.real
  have hmap := map_congruenceCoords hv hh
  rw [congruenceCoords_mul, ← Measure.map_map (measurable_congruenceCoords g)
    (measurable_congruenceCoords h)]
  conv_lhs => rw [hmap, Measure.map_smul _ (measurable_congruenceCoords _).aemeasurable,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, mul_comm]

theorem congJac_pow (hv : μ (haarLattice O F n) = 1) (hg : IsUnit g) (k : ℕ) :
    congJac O μ (g^k) = (congJac O μ g)^k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, congJac_one hv]
  | succ k ih => rw [pow_succ, pow_succ, congJac_mul hv (hg.pow k) hg, ih]

theorem congJac_involution (hv : μ (haarLattice O F n) = 1) (h : g*g = 1) :
    congJac O μ g = 1 := by
  have hg : IsUnit g := ⟨⟨g,g,h,h⟩,rfl⟩
  apply (pow_left_inj₀ (congJac_nonneg _ _ _) zero_le_one (by decide : 2 ≠ 0)).mp
  rw [sq, ← congJac_mul hv hg hg, h, congJac_one hv, one_pow]

theorem congJac_reverse (hv : μ (haarLattice O F n) = 1) (hg : IsUnit g)
    (hh : h*h = 1) (hgh : g*h*g = h) :
    congJac O μ g = 1 := by
  have hu : IsUnit h := ⟨⟨h,h,hh,hh⟩,rfl⟩
  have ht := congJac_involution hv
    (show (g*h)*(g*h) = 1 by rw [← Matrix.mul_assoc, hgh, hh])
  rwa [congJac_mul hv hg hu, congJac_involution hv hh, mul_one] at ht

end RamifiedSiegelSeries.Local

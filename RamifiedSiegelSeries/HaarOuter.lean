module

public import RamifiedSiegelSeries.HaarOne

/-!
# The rank-one intertwiner on the whole open cell

In the nonintegral chart the variable change is `y ↦ x² y − x`.
Translation does not affect the integral. Dilation contributes q^(-2r)
when x has exact denominator π^r.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory

variable {O F : Type*} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [IsFractionRing O F] [IsDiscreteValuationRing O] {π : O}
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin 1) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]
    [Finite (Level π 1)] {χ : F → ℂ} {f : Block 1 F → ℂ}

omit [IsDiscreteValuationRing O] in
theorem integral_one_affine (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    {x : F} {r : ℕ} {u : Oˣ}
    (hu : algebraMap O F (u : O) = algebraMap O F π ^ r * x)
    (g : (Sym2 (Fin 1) → F) → ℂ) :
    (∫ y, g (fun i => x^2 * y i - x) ∂μ) =
      ((Nat.card (Level π 1) : ℂ) ^ (2*r))⁻¹ * ∫ y, g y ∂μ := by
  have hx : x ≠ 0 := by
    intro he
    exact (u.isUnit.map (algebraMap O F)).ne_zero (hu.trans (by rw [he, mul_zero]))
  have hsq : algebraMap O F π ^ (2*r) * x^2 = algebraMap O F ((↑(u^2)) : O) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hu, mul_pow, Nat.mul_comm 2 r, pow_mul]
  let b : Sym2 (Fin 1) → F := fun _ => -x
  have hfun (y : Sym2 (Fin 1) → F) :
      (fun i => x^2 * y i - x) = b + dilate _ (pow_ne_zero 2 hx) y := by
    ext i
    change x^2 * y i - x = -x + x^2 * y i
    rw [sub_eq_add_neg, add_comm]
  simp_rw [hfun]
  rw [integral_dilate hl hv (pow_ne_zero 2 hx) (fun y => g (b+y)),
    integral_add_left_eq_self, Measure.real, dilate_volume_one (IsFractionRing.injective O F)
      hp.ne_zero hl hv (pow_ne_zero 2 hx) hsq, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast]

namespace RamifiedSection

theorem intertwiner_outer (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : ∀ x y, χ (x*y) = χ x * χ y) (hru : ∃ u : Oˣ, χ (algebraMap O F (u : O)) ≠ 1)
    (hi : Integrable (intertwiningKernel f 1) μ)
    {x : F} (hx : x ∉ Set.range (algebraMap O F)) {r : ℕ} {u : Oˣ}
    (hu : algebraMap O F (u : O) = algebraMap O F π ^ r * x) :
    intertwiner μ f (bigCell (symOne x)) =
      χ (x⁻¹) * ((Nat.card (Level π 1) : ℂ) ^ (2*r))⁻¹ * f (bigCell (symOne 0)) := by
  have hg (y : Sym2 (Fin 1) → F) : intertwiningKernel f (bigCell (symOne x)) y =
      χ (x⁻¹) * intertwiningKernel f 1 (fun i => x^2 * y i - x) := by
    simp only [intertwiningKernel, coordinate_symOne, Matrix.mul_one]
    exact hf.one_kernel hp hx _
  unfold intertwiner
  simp_rw [hg]
  rw [integral_const_mul, integral_one_affine hp hl hv hu, ← mul_assoc,
    ← hf.intertwiner_one hp hl hv hχ hru hi]
  rfl

omit [IsDiscreteValuationRing O] [IsFractionRing O F] [IsDomain O] [MeasurableAdd₂ F]
    [MeasurableMul F] [SigmaFinite μ] [μ.IsAddLeftInvariant] [Finite (Level π 1)] in
theorem intertwiner_inner (hf : RamifiedSection π 1 χ f)
    {x : F} (hx : x ∈ Set.range (algebraMap O F)) :
    intertwiner μ f (bigCell (symOne x)) = intertwiner μ f (bigCell (symOne 0)) := by
  unfold intertwiner intertwiningKernel
  simp_rw [coordinate_symOne, hf.one_kernel_integral hx]

end RamifiedSection

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.HaarOneShell
public import RamifiedSiegelSeries.HaarConvergence
public import RamifiedSiegelSeries.IntegralEquation

/-!
# Absolute convergence in rank one

For any ramified section at level one, the condition ‖χ(π)‖ > q
implies convergence at both Weyl elements and on the whole open cell.
No support assumption or bound on values of the section is required.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory

variable {O F : Type*} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [IsFractionRing O F] [IsDiscreteValuationRing O] {π : O}
    [MeasurableSpace F] [MeasurableAdd F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin 1) → F)} [μ.IsAddLeftInvariant]
    [∀ r, Fintype (Level π r)] {χ : F → ℂ} {f : Block 1 F → ℂ}

namespace RamifiedSection

theorem integrable_one (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : UnitParameter O χ) (hr : AbsoluteRegion π 1 χ) :
    Integrable (intertwiningKernel f 1) μ := by
  unfold intertwiningKernel
  simp only [Matrix.mul_one]
  refine integrable_of_shellBound (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp) ?_ (hf.one_bound hp hχ hr)
  refine (measurable_of_scaled_period (IsFractionRing.injective O F) hp.ne_zero hl
    (denominator_of_dvr F hp) (one_ne_zero (α := F)) (f := fun X => f (bigCell X)) ?_).aestronglyMeasurable
  intro X Y D he
  rw [one_smul] at he
  rw [← bigCell_mul_unipotent Y _ _ he, hf.toSiegel.mul_unipotent]

theorem integrable_w (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : UnitParameter O χ) (hr : AbsoluteRegion π 1 χ) :
    Integrable (intertwiningKernel f (bigCell (symOne 0))) μ := by
  have h0 : fractionSym F π 0 (symOne 0) = symOne 0 := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [fractionSym_apply, symOne_apply, symOne_apply, map_zero, mul_zero]
  have hb := hf.w_bound hp hχ hr
  rw [← h0] at hb ⊢
  exact intertwiningKernel_integrable hl hv (denominator_of_dvr F hp) hp.ne_zero hf _ hb

theorem integrable_series_one (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : UnitParameter O χ) (hr : AbsoluteRegion π 1 χ)
    {ψ : AddChar F ℂ} (hψ : ConductorZero π ψ) (C : Matrix (Fin 1) (Fin 1) O) :
    Integrable (siegelIntegrand ψ C (fun X => f (bigCell X))) μ :=
  siegelIntegrand_integrable hl hv (denominator_of_dvr F hp) hψ hf C (hf.one_bound hp hχ hr)

end RamifiedSection

section Affine
variable [MeasurableAdd₂ F] [SigmaFinite μ]

theorem integrable_one_affine (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    {x : F} (hx : x ∉ Set.range (algebraMap O F))
    {g : (Sym2 (Fin 1) → F) → ℂ} (hg : Integrable g μ) :
    Integrable (fun y => g (fun i => x^2 * y i - x)) μ := by
  obtain ⟨r,u,hu⟩ := one_exact_denominator hp hx
  have hx' : x ≠ 0 := fun e => hx ⟨0, by rw [map_zero, e]⟩
  have hsq : algebraMap O F π ^ (2*r) * x^2 = algebraMap O F ((↑(u^2)) : O) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hu, mul_pow, Nat.mul_comm 2 r, pow_mul]
  let b : Sym2 (Fin 1) → F := fun _ => -x
  let e := dilate (Sym2 (Fin 1)) (pow_ne_zero 2 hx')
  have hg' : Integrable (fun y => g (b + y)) μ := by
    exact (MeasurableEquiv.addLeft b).measurableEmbedding.integrable_map_iff.mp
      (show Integrable g (μ.map (b + ·)) by rw [map_add_left_eq_self]; exact hg)
  have he : Integrable ((fun y => g (b + y)) ∘ e) μ := by
    apply e.measurableEmbedding.integrable_map_iff.mp
    unfold e
    rw [map_dilate hl hv, dilate_volume_one (IsFractionRing.injective O F)
      hp.ne_zero hl hv (pow_ne_zero 2 hx') hsq]
    exact hg'.smul_measure (ENNReal.inv_ne_top.mpr
      (pow_ne_zero _ (by exact_mod_cast Nat.card_pos.ne')))
  refine he.congr (Filter.Eventually.of_forall fun y => congrArg g ?_)
  ext i
  change -x + x^2 * y i = x^2 * y i - x
  rw [sub_eq_add_neg, add_comm]

namespace RamifiedSection

theorem integrable_cell (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : UnitParameter O χ) (hr : AbsoluteRegion π 1 χ) (X : Sym 1 F) :
    Integrable (intertwiningKernel f (bigCell X)) μ := by
  let x := X.val 0 0
  have he : X = symOne x := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  rw [he]
  by_cases hx : x ∈ Set.range (algebraMap O F)
  · have hi := hf.integrable_w hp hl hv hχ hr
    unfold intertwiningKernel at hi ⊢
    simp only [coordinate_symOne, hf.one_kernel_integral hx] at hi ⊢
    exact hi
  · have hi := (integrable_one_affine hp hl hv hx (hf.integrable_one hp hl hv hχ hr)).const_mul
      (χ x⁻¹)
    unfold intertwiningKernel at hi ⊢
    simp only [coordinate_symOne, Matrix.mul_one, hf.one_kernel hp hx] at hi ⊢
    exact hi

theorem convergesAt_one (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hχ : UnitParameter O χ) (hr : AbsoluteRegion π 1 χ) (d : ℕ) :
    ConvergesAt π d μ f :=
  fun _ => hf.integrable_cell hp hl hv hχ hr _

end RamifiedSection

end Affine
end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.ModuleRows
public import RamifiedSiegelSeries.ModuleFactorCongruence
public import RamifiedSiegelSeries.ModuleDescentConditions

/-!
# Tuples indexed by all nonsingular integral symmetric matrices

A tuple is specified by its values on the uncentered series parameter.
Every such index has a unique polynomial tuple, and the set of tuples
itself is unchanged on restricting the indices to diagonal forms.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule.Datum
open Polynomial Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F) {n : ℕ}

/-- All polynomial tuples arising from nonsingular integral symmetric indices. -/
def forms (n : ℕ) : Set (Fin (n+1) → ℂ[X]) :=
  {v | ∃ B : Matrix (Fin n) (Fin n) O, B.IsSymm ∧ B.det ≠ 0 ∧ ∀ (σ : ℂ) t,
    (v t).eval (q π ^ (-σ)) = uncenteredSeries π (D.μ n) D.ψ B D.ω σ t}

private theorem exists_form_row (B : Matrix (Fin n) (Fin n) O) (hs : B.IsSymm)
    (hd : B.det ≠ 0) :
    ∃ w ∈ D.rows n (fun _ => True), ∀ (σ : ℂ) (t : Fin (n+1)),
      (w t.val).eval (q π ^ (-σ)) = uncenteredSeries π (D.μ n) D.ψ B D.ω σ t := by
  obtain ⟨A,α,hα,he⟩ :=
    uncenteredSeries_diagonal (D.hl n) (D.hv n) D.hp D.ht D.hψ D.hω B hs hd
  exact ⟨D.row A α hα,⟨A,α,hα,trivial,rfl⟩,fun σ t =>
    (D.row_eval A α hα t σ).trans (he σ t).symm⟩

/-- The polynomial tuple of a given matrix exists and is determined by
the integral for every complex parameter and every standard section. -/
theorem existsUnique_form (B : Matrix (Fin n) (Fin n) O) (hs : B.IsSymm)
    (hd : B.det ≠ 0) :
    ∃! v : Fin (n+1) → ℂ[X], ∀ (σ : ℂ) t,
      (v t).eval (q π ^ (-σ)) = uncenteredSeries π (D.μ n) D.ψ B D.ω σ t := by
  obtain ⟨w,_,hw⟩ := D.exists_form_row B hs hd
  refine ⟨coordinates n w,hw,fun v hv => ?_⟩
  funext t
  exact polynomial_ext D.hp fun σ => (hv σ t).trans (hw σ t).symm

/-- Restriction to diagonal indices preserves the whole generating set. -/
theorem forms_eq (n : ℕ) : D.forms n = coordinates n '' D.rows n (fun _ => True) := by
  ext v
  constructor
  · rintro ⟨B,hs,hd,hv⟩
    obtain ⟨w,hw,he⟩ := D.exists_form_row B hs hd
    refine ⟨w,hw,?_⟩
    funext t
    exact polynomial_ext D.hp fun σ => (he σ t).trans (hv σ t).symm
  · rintro ⟨w,⟨A,α,hα,_,rfl⟩,rfl⟩
    refine ⟨diagonal (diagonalData π A α),isSymm_diagonal _,?_,fun σ t => D.row_eval A α hα t σ⟩
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (pow_ne_zero _ D.hp.ne_zero) (hα i).ne_zero

end RamifiedSiegelSeries.Local.SiegelModule.Datum

module

public import RamifiedSiegelSeries.HaarJacobian
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Triviality of the congruence Jacobian on SL

Transvections and two-entry special diagonals are each the product
of two involutions. Positivity of the Jacobian then deals with both
generators, over arbitrary fields, including characteristic two.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open Matrix MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]

theorem diag2n_reverse {i j : Fin n} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    (SpecialLinearGroup.diag2n hij a ha).val * Matrix.swap F i j *
      (SpecialLinearGroup.diag2n hij a ha).val = Matrix.swap F i j := by
  let D := fun k => if k = i then a else if k = j then a⁻¹ else 1
  let E := fun k => if k = i then a⁻¹ else if k = j then a else 1
  have he : Matrix.swap F i j * diagonal D = diagonal E * Matrix.swap F i j := by
    ext k l
    rw [mul_diagonal, diagonal_mul]
    by_cases h : k = i
    · subst k
      have hw : Matrix.swap F i j i l = (1 : Matrix (Fin n) (Fin n) F) j l := by
        simpa only [Matrix.mul_one] using swap_mul_apply_left i j l
          (1 : Matrix (Fin n) (Fin n) F)
      by_cases h' : j = l
      · subst l
        simp [hw, D, E, hij.symm]
      · simp [hw, Matrix.one_apply_ne h']
    by_cases h' : k = j
    · subst k
      have hw : Matrix.swap F i j j l = (1 : Matrix (Fin n) (Fin n) F) i l := by
        simpa only [Matrix.mul_one] using swap_mul_apply_right i j l
          (1 : Matrix (Fin n) (Fin n) F)
      by_cases h'' : i = l
      · subst l
        simp [hw, D, E, hij.symm]
      · simp [hw, Matrix.one_apply_ne h'']
    have hw : Matrix.swap F i j k l = (1 : Matrix (Fin n) (Fin n) F) k l := by
      simpa only [Matrix.mul_one] using swap_mul_of_ne (b := l) h h'
        (1 : Matrix (Fin n) (Fin n) F)
    by_cases h'' : k = l
    · subst l
      simp [hw, D, E, h, h']
    · simp [hw, Matrix.one_apply_ne h'']
  have hde : diagonal D * diagonal E = 1 := by
    rw [diagonal_mul_diagonal]
    have h : (fun k => D k * E k) = fun _ => (1 : F) := by
      ext k
      by_cases hi : k = i
      · simp [D, E, hi, ha]
      by_cases hj : k = j <;> simp [D, E, hi, hj, ha, hij.symm]
    rw [h, diagonal_one]
  change diagonal D * _ * diagonal D = _
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, hde, Matrix.one_mul]

theorem transvection_reverse {i j : Fin n} (hij : i ≠ j) (a : F) :
    ∃ S : Matrix (Fin n) (Fin n) F, S*S = 1 ∧
      Matrix.transvection i j a * S * Matrix.transvection i j a = S := by
  let D := fun k => if k = i then (-1 : F) else 1
  refine ⟨diagonal D, ?_, ?_⟩
  · rw [diagonal_mul_diagonal]
    have h : (fun k => D k * D k) = fun _ => (1 : F) := by
      ext k
      by_cases hi : k = i <;> simp [D, hi]
    rw [h, diagonal_one]
  have he : diagonal D * Matrix.transvection i j a =
      Matrix.transvection i j (-a) * diagonal D := by
    rw [Matrix.transvection, Matrix.transvection, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext k l
    rw [diagonal_mul, mul_diagonal]
    by_cases h : k = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := h
      simp [D, hij.symm]
    · have hn : ¬ (i = k ∧ j = l) := fun he => h ⟨he.1.symm, he.2.symm⟩
      simp [hn]
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same i j hij]
  simp [Matrix.transvection]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]

theorem congJac_special (hv : μ (haarLattice O F n) = 1)
    (M : SpecialLinearGroup (Fin n) F) : congJac O μ M.val = 1 := by
  rcases subsingleton_or_nontrivial (Fin n) with h | h
  · rw [Subsingleton.elim M 1]
    exact congJac_one hv
  have hu (A : SpecialLinearGroup (Fin n) F) : IsUnit A.val :=
    (isUnit_iff_isUnit_det _).mpr (by rw [A.property]; exact isUnit_one)
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun A => congJac O μ A.val = 1) M ?_ ?_ ?_
  · intro i j hij a ha
    exact congJac_reverse hv (hu _) (Matrix.swap_mul_self (R := F) i j) (diag2n_reverse hij a ha)
  · intro i j hij a
    obtain ⟨S,hS,hT⟩ := transvection_reverse hij a
    exact congJac_reverse hv (hu _) hS hT
  · intro A B hA hB
    change congJac O μ (A.val * B.val) = 1
    rw [congJac_mul hv (hu A) (hu B), hA, hB, one_mul]

end RamifiedSiegelSeries.Local

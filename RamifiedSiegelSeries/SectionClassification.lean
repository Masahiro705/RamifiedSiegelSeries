module

public import RamifiedSiegelSeries.SectionRankOne

/-! # Determination by the two values at 1 and w

The explicit rank-one section agrees on the symplectic group with
every section with the corresponding normalizations.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {F : Type*} [Field F]

theorem one_factorization (A B C D : Matrix (Fin 1) (Fin 1) F)
    (hsp : fromBlocks A B C D ∈ symplecticGroup (Fin 1) F) (hc : C 0 0 ≠ 0) :
    fromBlocks A B C D = fromBlocks (symOne ((C 0 0)⁻¹)).val A 0 C *
      bigCell (symOne (D 0 0 / C 0 0)) := by
  rw [one_symplectic_iff] at hsp
  rw [bigCell, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.mul_neg,
    neg_zero, true_and]
  constructor
  · refine Matrix.ext fun i j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, symOne_apply]
    apply mul_left_cancel₀ hc
    rw [mul_add, mul_neg, mul_inv_cancel₀ hc, mul_left_comm, mul_div_cancel₀ _ hc]
    rw [← hsp]
    ring
  · refine Matrix.ext fun i j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
      symOne_apply, mul_div_cancel₀ _ hc]

variable {O : Type*} [CommRing O] [IsDomain O] [Algebra O F] [IsFractionRing O F]
    [IsDiscreteValuationRing O] {π : O} {χ : F → ℂ} {f : Block 1 F → ℂ}

theorem RamifiedSection.one_classification (h : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (X : Block 1 F) (hsp : X ∈ symplecticGroup (Fin 1) F) :
    f X = rankOneSection O χ (f 1) (f (bigCell (symOne 0))) X := by
  obtain ⟨A,B,C,D,rfl⟩ : ∃ A B C D, X = fromBlocks A B C D :=
    ⟨_,_,_,_,(fromBlocks_toBlocks X).symm⟩
  by_cases hc : C 0 0 = 0
  · have hC : C = 0 := Matrix.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hc, Matrix.zero_apply]
    subst C
    have hd : D 0 0 ≠ 0 := by
      rw [one_symplectic_iff, Matrix.zero_apply, zero_mul, sub_zero] at hsp
      exact right_ne_zero_of_mul (hsp ▸ one_ne_zero : A 0 0 * D 0 0 ≠ 0)
    simpa [rankOneSection, rankOneRow, hd, det_fin_one] using h.2.1 A B D hsp 1
  have hp' : fromBlocks (symOne ((C 0 0)⁻¹)).val A 0 C ∈ symplecticGroup (Fin 1) F := by
    simp [one_symplectic_iff, inv_mul_cancel₀ hc]
  simp only [rankOneSection, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  rw [one_factorization _ _ _ _ hsp hc, h.2.1 _ _ _ hp', det_fin_one, h.one_cell hp]
  have he : D 0 0 / C 0 0 ∈ Set.range (algebraMap O F) ↔
      ∃ t : O, D 0 0 = C 0 0 * algebraMap O F t := by
    apply exists_congr
    intro t
    rw [eq_div_iff hc, mul_comm, eq_comm]
  rw [rankOneRow, if_congr he rfl rfl]
  split
  · rfl
  · rw [← mul_assoc, ← hm, mul_div_cancel₀ _ hc]

end RamifiedSiegelSeries.Local

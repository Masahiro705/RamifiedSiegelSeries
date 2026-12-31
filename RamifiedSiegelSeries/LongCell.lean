module

public import RamifiedSiegelSeries.LongRow

/-!
# Support of the long section

The bottom row determines the integral upper translation. Symplecticity
forces the translation matrix to be symmetric. Multiplication by its
big-cell inverse then leaves a parabolic matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {χ : F → ℂ}

theorem long_weyl (R : Type*) [CommRing R] (n : ℕ) :
    weyl R (Fin.last n) = fromBlocks 0 (-1) 1 0 := by
  simp [weyl]

theorem long_bigCell_mem (X : Sym n F) : bigCell X ∈ symplecticGroup (Fin n) F := by
  simp [bigCell, SymplecticGroup.fromBlocks_mem_iff, X.property.eq]

theorem long_weyl_times (S : Sym n O) :
    (weyl O (Fin.last n)).map (algebraMap O F) *
      (fromBlocks 1 S.val 0 1).map (algebraMap O F) = bigCell (integralSym F S) := by
  rw [← Matrix.map_mul, long_weyl, fromBlocks_multiply]
  simp [bigCell, integralSym, fromBlocks_map]
  rw [← RingHom.mapMatrix_apply, map_neg, map_one]

theorem longRow_bigCell (O : Type*) [CommRing O] [Algebra O F] (X : Sym n F) :
    LongRow O (bigCell X) ↔ symEntryEquiv n F X ∈ haarLattice O F n := by
  constructor
  · rintro ⟨_,_,M,hM⟩ p
    rw [bigCell, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁, Matrix.one_mul] at hM
    induction p using Sym2.inductionOn with
    | mk i j =>
      change ∃ a : O, algebraMap O F a = X.val i j
      rw [hM]
      exact ⟨M i j, rfl⟩
  · intro hx
    choose a ha using (show ∀ p, ∃ b : O, algebraMap O F b = symEntryEquiv n F X p from hx)
    refine ⟨long_bigCell_mem X, isUnit_one, ((symEntryEquiv n O).symm a).val, ?_⟩
    rw [bigCell, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.one_mul]
    exact Matrix.ext fun i j => (ha s(i,j)).symm

theorem longSection_bigCell (O : Type*) [CommRing O] [Algebra O F] (h1 : χ 1 = 1) (X : Sym n F) :
    longSection O χ (bigCell X) = if symEntryEquiv n F X ∈ haarLattice O F n then 1 else 0 := by
  rw [longSection, longRow_bigCell, bigCell, toBlocks_fromBlocks₂₁, det_one, h1]

theorem LongRow.symmetric (hι : Function.Injective (algebraMap O F)) {g : Block n F}
    (hg : LongRow O g) {M : Matrix (Fin n) (Fin n) O}
    (hM : g.toBlocks₂₂ = g.toBlocks₂₁ * M.map (algebraMap O F)) : M.IsSymm := by
  have ht := SymplecticGroup.transpose_mem hg.1
  rw [← fromBlocks_toBlocks g, fromBlocks_transpose] at ht
  have h := (SymplecticGroup.fromBlocks_mem_iff.mp ht).2.1
  rw [transpose_transpose, transpose_transpose, hM, transpose_mul, ← Matrix.mul_assoc] at h
  have hu := (isUnit_transpose _).mpr hg.2.1
  have hm := hg.2.1.mul_left_cancel (hu.mul_right_cancel h)
  exact IsSymm.ext fun i j => hι (congrArg (fun N => N i j) hm)

theorem LongRow.support (π : O) (hι : Function.Injective (algebraMap O F))
    {g : Block n F} (hg : LongRow O g) : InStandardCell π (Fin.last n) g := by
  obtain ⟨M, hM⟩ := hg.2.2
  let S : Sym n O := ⟨M, hg.symmetric hι hM⟩
  let X := integralSym F S
  let P := g * (bigCell X)⁻¹
  have hp : P ∈ symplecticGroup (Fin n) F := mul_mem hg.1 (long_inv_mem (long_bigCell_mem X))
  have hP : P.toBlocks₂₁ = 0 := by
    have hi := long_bigCell_mem X
    rw [bigCell] at hi
    unfold P
    rw [bigCell, long_block_inv hi, ← fromBlocks_toBlocks g, fromBlocks_multiply,
      toBlocks_fromBlocks₂₁, transpose_one, Matrix.mul_neg, Matrix.mul_one, X.property.eq, hM]
    exact add_neg_cancel _
  have he : fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ 0 P.toBlocks₂₂ = P := by
    rw [← hP, fromBlocks_toBlocks]
  refine ⟨P.toBlocks₁₁, P.toBlocks₁₂, P.toBlocks₂₂, 1, S.val, 0, 1,
    he.symm ▸ hp, upper_symplectic S, fun _ _ => dvd_zero _, by rw [det_one]; exact isUnit_one, ?_⟩
  rw [he, Matrix.mul_assoc, long_weyl_times]
  change g = g * (bigCell X)⁻¹ * bigCell X
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (SymplecticGroup.symplectic_det (long_bigCell_mem X)),
    Matrix.mul_one]

end RamifiedSiegelSeries.Local

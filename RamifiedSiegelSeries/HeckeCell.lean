module

public import RamifiedSiegelSeries.HeckeState
public import RamifiedSiegelSeries.HeckeDigits

/-! # A normalized Hecke step appends two digits to the averaging ball -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n r : ℕ}
    {χ : F → ℂ} {f : Block n F → ℂ}

def scaledCell (π : O) (Y : Sym n F) : Block n F :=
  bigCell ⟨algebraMap O F π • Y.val,Y.property.smul _⟩

def cellValue (π : O) (f : Block n F → ℂ) (r : ℕ) (A : Sym n (Level π r)) :=
  f (scaledCell π (fractionSym F π r (symRep π r A)))

theorem K1Invariant.scaled_add (hf : K1Invariant π f) (Y Z : Sym n F) (D : Sym n O)
    (he : Y.val = Z.val + (integralSym F D).val) :
    f (scaledCell π Y) = f (scaledCell π Z) := by
  let S : Sym n O := ⟨π • D.val,D.property.smul _⟩
  have hs : (residue π 1).mapMatrix S.val = 0 := by
    ext i j
    exact (residue_zero_iff _ _ _).mpr (by rw [pow_one]; exact dvd_mul_right _ _)
  have hk := hf _ (upper_symplectic S)
    (principal_blocks.mpr ⟨map_one _,hs,map_zero _,map_one _⟩) (scaledCell π Z)
  have ha : (fromBlocks 1 S.val 0 1).map (algebraMap O F) =
      unipotent (integralSym F S) := by simp [unipotent,integralSym,fromBlocks_map]
  have hb : algebraMap O F π • Y.val =
      algebraMap O F π • Z.val + (integralSym F S).val := by
    rw [he,smul_add]
    congr 1
    ext i j
    simp [integralSym,S]
  rw [ha,scaledCell,bigCell_mul_unipotent _ _ ⟨_,Y.property.smul _⟩ hb] at hk
  exact hk

variable [IsDomain O] [IsFractionRing O F]

theorem K1Invariant.cell_reduce (hf : K1Invariant π f) (hp : Irreducible π)
    (r : ℕ) (A : Sym n O) :
    cellValue π f r (reduceSym π r A) = f (scaledCell π (fractionSym F π r A)) := by
  obtain ⟨D,hD⟩ := fractionSym_add_integral F hp.ne_zero
    (reduceSym_symRep π r (reduceSym π r A))
  exact hf.scaled_add _ _ D hD

omit [IsDomain O] in
theorem hecke_cell (hp : Irreducible π) (A : Sym n (Level π r)) (B : Sym n (Level π 2)) :
    scaledCell π (fractionSym F π r (symRep π r A)) *
        unipotent (integralSym F (heckeDigit π B)) * heckeDiag F π n =
      fromBlocks ((algebraMap O F π)⁻¹ • 1) 0 0 (algebraMap O F π • 1) *
        scaledCell π (fractionSym F π (r+2) (combineDigits π r A B)) := by
  have h := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  simp only [scaledCell, bigCell, heckeDiag, unipotent, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
    Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, fromBlocks_inj]
  refine ⟨by simp,by simp,by simp,?_⟩
  ext i j
  simp only [neg_zero,Matrix.zero_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,integralSym,heckeDigit,
    Matrix.map_apply,fractionSym_apply,combineDigits,map_mul,map_add,map_pow,pow_add]
  field_simp
  ring

variable [Fintype (Level π 2)] [DecidableEq (Level π 2)]

theorem PrincipalSection.transfer_cell (hf : PrincipalSection π χ f) (hp : Irreducible π)
    (hχ : TameQuadratic π χ) (A : Sym n (Level π r)) :
    cellValue π (transfer π χ f) r A =
      ∑ B : Sym n (Level π 2), cellValue π f (r+2) (digitEquiv hp n r (A,B)) := by
  have h := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  unfold cellValue transfer hecke
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hd : fromBlocks ((algebraMap O F π)⁻¹ • 1) 0 0 (algebraMap O F π • 1) ∈
      symplecticGroup (Fin n) F := by simpa using (diag_mem (n := n) (inv_ne_zero h))
  rw [hecke_cell hp, hf.2 _ _ _ hd, det_smul, det_one, Fintype.card_fin, mul_one, ← mul_assoc,
    ← hχ.1, inv_mul_cancel₀ (pow_ne_zero _ h), hχ.one, one_mul]
  exact (hf.1.cell_reduce hp (r+2) (combineDigits π r A B)).symm

end RamifiedSiegelSeries.Local

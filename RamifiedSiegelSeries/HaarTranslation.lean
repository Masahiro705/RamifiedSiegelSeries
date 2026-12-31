module

public import RamifiedSiegelSeries.SectionRamified
public import RamifiedSiegelSeries.StandardOperator

/-!
# An integral conjugate of a small translation

Writing X = A / d, the translation by d²P at the source of the
intertwining kernel acts on the right by an integral symplectic matrix
provided A and P are integral. Its lower two blocks have the required
congruences if P has entries in the level ideal.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n c r : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

/-- The multiplier on the right after moving a translation across the big cell. -/
def translationBlock (d : O) (A P : Sym n O) : Block n O :=
  fromBlocks (1 + d • (A.val * P.val)) (A.val * P.val * A.val)
    (-(d • d • P.val)) (1 - d • (P.val * A.val))

theorem translationBlock_mem (d : O) (A P : Sym n O) :
    translationBlock d A P ∈ symplecticGroup (Fin n) O := by
  rw [translationBlock, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_add, transpose_sub, transpose_one, transpose_smul, transpose_mul,
    transpose_neg, A.property.eq, P.property.eq, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

theorem translationBlock_mul (d : F) (A P X : Sym n F) (hX : d • X.val = A.val) :
    bigCell X * translationBlock d A P =
      unipotent ⟨d • d • P.val, (P.property.smul d).smul d⟩ * bigCell X := by
  have h₁ : X.val * (d • d • P.val) = d • (A.val * P.val) := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, hX, Matrix.mul_smul]
  have h₂ : (d • d • P.val) * X.val = d • (P.val * A.val) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, hX]
  have h₃ : X.val * (d • (P.val * A.val)) = A.val * P.val * A.val := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, hX, Matrix.mul_assoc]
  simp only [bigCell, translationBlock, unipotent, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add,
    neg_neg, h₁, h₂, Matrix.mul_sub, h₃]
  simp [sub_eq_add_neg, add_left_comm, add_comm]

theorem translationBlock_map (d : O) (A P : Sym n O) :
    (translationBlock d A P).map (algebraMap O F) =
      translationBlock (algebraMap O F d) (integralSym F A) (integralSym F P) := by
  have hsmul (S : Matrix (Fin n) (Fin n) O) :
      (d • S).map (algebraMap O F) = algebraMap O F d • S.map (algebraMap O F) :=
    Matrix.ext fun i j => map_mul (algebraMap O F) d (S i j)
  have h1 : (1 : Matrix (Fin n) (Fin n) O).map (algebraMap O F) = 1 :=
    map_one (algebraMap O F).mapMatrix
  have hadd (S T : Matrix (Fin n) (Fin n) O) :
      (S + T).map (algebraMap O F) = S.map (algebraMap O F) + T.map (algebraMap O F) :=
    map_add (algebraMap O F).mapMatrix S T
  have hsub (S T : Matrix (Fin n) (Fin n) O) :
      (S - T).map (algebraMap O F) = S.map (algebraMap O F) - T.map (algebraMap O F) :=
    map_sub (algebraMap O F).mapMatrix S T
  have hneg (S : Matrix (Fin n) (Fin n) O) :
      (-S).map (algebraMap O F) = -(S.map (algebraMap O F)) :=
    map_neg (algebraMap O F).mapMatrix S
  simp only [translationBlock, integralSym, fromBlocks_map, hadd, hsub, hneg, Matrix.map_mul,
    h1, hsmul]

theorem RamifiedSection.translation (hf : RamifiedSection π c χ f)
    (B : Block n F) (d : O) (A P : Sym n O) (hP : ∀ i j, π^c ∣ P.val i j) :
    f (B * (translationBlock d A P).map (algebraMap O F)) = f B := by
  have hl (i j : Fin n) : π^c ∣ (-(d • d • P.val)) i j := by
    rw [Matrix.neg_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hP i j) _) _)
  have hd (i j : Fin n) : π^c ∣ (1 - d • (P.val * A.val)) i j -
      (1 : Matrix (Fin n) (Fin n) O) i j := by
    rw [Matrix.sub_apply, sub_right_comm, sub_self, zero_sub, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
    exact dvd_neg.mpr <| dvd_mul_of_dvd_right (Finset.dvd_sum
      fun k _ => dvd_mul_of_dvd_left (hP i k) _) _
  exact (hf.2.2 _ _ _ _ (translationBlock_mem d A P) hl B).trans
    (by rw [hf.1 _ (det_principal hd), one_mul])

/-- At a right translate of depth r, shifting a kernel argument
by the lattice of depth 2r+c does not affect the value. -/
theorem RamifiedSection.kernel_period (hf : RamifiedSection π c χ f)
    (hp : algebraMap O F π ≠ 0) (A D : Sym n O) (Y Z : Sym n F)
    (hZ : Z.val = Y.val + (algebraMap O F π ^ r) • (algebraMap O F π ^ r) •
      (algebraMap O F π ^ c) • (integralSym F D).val) :
    f (bigCell Z * bigCell (fractionSym F π r A)) =
      f (bigCell Y * bigCell (fractionSym F π r A)) := by
  let P : Sym n O := ⟨π ^ c • D.val, D.property.smul _⟩
  have hP (i j : Fin n) : π^c ∣ P.val i j := dvd_mul_right _ _
  have hD : (integralSym F P).val = (algebraMap O F π ^ c) • (integralSym F D).val := by
    refine Matrix.ext fun i j => ?_
    change algebraMap O F (π ^ c * D.val i j) = algebraMap O F π ^ c * algebraMap O F (D.val i j)
    rw [map_mul, map_pow]
  have hA : (algebraMap O F π ^ r) • (fractionSym F π r A).val = (integralSym F A).val := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, fractionSym_apply, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hp)]
    rfl
  have h := hf.translation (bigCell Y * bigCell (fractionSym F π r A)) (π ^ r) A P hP
  rw [translationBlock_map, map_pow, Matrix.mul_assoc, translationBlock_mul _ _ _ _ hA,
    ← Matrix.mul_assoc, bigCell_mul_unipotent _ _ Z (by rw [hZ, ← hD])] at h
  exact h

end RamifiedSiegelSeries.Local

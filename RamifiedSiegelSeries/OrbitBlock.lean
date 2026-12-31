module

public import RamifiedSiegelSeries.WeylTransport
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Bottom rows for the action on degree-one neighbours

The change of a dual vector contributes a rank-one update to the lower
right block. Its determinant is unchanged, since the functional in the
update annihilates the original direction.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

private theorem orbit_bottom (v w u : Fin n → R) (b : R)
    (d : Matrix (Fin n) (Fin n) R) (hw : v ⬝ᵥ w = 1) (hu : u ⬝ᵥ v = b - 1) :
    -vecMulVec (d *ᵥ v) v * (1 + (b - 1) • vecMulVec w v) +
      (d + vecMulVec (d *ᵥ v) u) * vecMulVec v v = 0 ∧
    (-vecMulVec (d *ᵥ v) v * (-vecMulVec w w) +
      (d + vecMulVec (d *ᵥ v) u) * (1 - vecMulVec v w)).det = d.det := by
  constructor
  · rw [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
      hw, one_smul, Matrix.add_mul, vecMulVec_mul_vecMulVec, hu, vecMulVec_smul,
      mul_vecMulVec, neg_add_cancel]
  · have h : (u - (b - 1) • w) ⬝ᵥ v = 0 := by
      rw [sub_dotProduct, hu, smul_dotProduct, dotProduct_comm w, hw, smul_eq_mul, mul_one,
        sub_self]
    have e : -vecMulVec (d *ᵥ v) v * (-vecMulVec w w) +
        (d + vecMulVec (d *ᵥ v) u) * (1 - vecMulVec v w) =
        d * (1 + vecMulVec v (u - (b - 1) • w)) := by
      rw [neg_mul_neg, vecMulVec_mul_vecMulVec, hw, one_smul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.add_mul, vecMulVec_mul_vecMulVec, hu, mul_vecMulVec, Matrix.mul_add, Matrix.mul_one,
        mul_vecMulVec, vecMulVec_sub]
      abel
    rw [e, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, h, add_zero,
      mul_one]

theorem orbit_blocks (a B d : Matrix (Fin n) (Fin n) R) (v w w' : Fin n → R) (b b' : R)
    (ha : aᵀ * d = 1) (hw : v ⬝ᵥ w = 1) (hw' : (d *ᵥ v) ⬝ᵥ w' = 1)
    (hb : b' = b + (d *ᵥ v) ⬝ᵥ (B *ᵥ v)) (P Q : Matrix (Fin n) (Fin n) R) :
    let K := fromBlocks (1 + (b - 1) • vecMulVec w v) (-vecMulVec w w)
      (vecMulVec v v) (1 - vecMulVec v w)
    let L := fromBlocks P Q (-vecMulVec (d *ᵥ v) (d *ᵥ v)) (1 + (b' - 1) • vecMulVec (d *ᵥ v) w')
    let M := L * fromBlocks a B 0 d * K
    M.toBlocks₂₁ = 0 ∧ M.toBlocks₂₂.det = d.det := by
  let u := (b' - 1) • (w' ᵥ* d) - (d *ᵥ v) ᵥ* B
  have hu : u ⬝ᵥ v = b - 1 := by
    dsimp only [u]
    rw [sub_dotProduct, smul_dotProduct, ← dotProduct_mulVec,
      ← dotProduct_mulVec, dotProduct_comm w', hw', smul_eq_mul, mul_one, hb]
    ring
  have hv : (d *ᵥ v) ᵥ* a = v := by
    rw [← mulVec_transpose, mulVec_mulVec, ha, one_mulVec]
  have he : -vecMulVec (d *ᵥ v) (d *ᵥ v) * B + (1 + (b' - 1) • vecMulVec (d *ᵥ v) w') * d =
      d + vecMulVec (d *ᵥ v) u := by
    dsimp only [u]
    rw [Matrix.neg_mul, vecMulVec_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      vecMulVec_mul, vecMulVec_sub, vecMulVec_smul]
    abel
  dsimp only
  rw [fromBlocks_multiply, he]
  simp only [Matrix.mul_zero, add_zero]
  rw [Matrix.neg_mul, vecMulVec_mul,
    hv, fromBlocks_multiply, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  exact orbit_bottom v w u b d hw hu

end RamifiedSiegelSeries.Local

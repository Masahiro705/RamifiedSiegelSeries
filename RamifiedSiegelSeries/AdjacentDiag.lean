module

public import RamifiedSiegelSeries.Neighbour

/-! # The degree-one correspondence on a coordinate line

Restricting the neighbour to a single symplectic plane gives the matrix
`!![b,-1;1,0]`. We factor it at the boundary between the two parts of a
partial Weyl representative. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

namespace Adjacent

private def scaleAt (l : Fin n) (x : O) :=
  diagonal (fun j => if j = l then x else 1)

private def shiftAt (l : Fin n) (x : O) :=
  diagonal (fun j => if j = l then x else 0)

private theorem det_scaleAt (l : Fin n) (x : O) : (scaleAt l x).det = x := by
  simp [scaleAt, det_diagonal]

private theorem parab_mem (l : Fin n) {x z : O} (hx : x*z = 1) (y : O) :
    fromBlocks (scaleAt l x) (shiftAt l y) 0 (scaleAt l z) ∈ symplecticGroup (Fin n) O := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp only [scaleAt, shiftAt, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
    diagonal_transpose, diagonal_mul_diagonal, diagonal_eq_diagonal_iff, diagonal_eq_one,
    true_and]
  exact ⟨fun j => mul_comm _ _, funext fun j => by split <;> simp [hx]⟩

private theorem coord (l : Fin n) (b : O) :
    neighbour (Pi.single l 1) (Pi.single l 1) b =
    fromBlocks (scaleAt l b) (shiftAt l (-1)) (shiftAt l 1) (scaleAt l 0) := by
  simp only [neighbour, fromBlocks_inj, scaleAt, shiftAt]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    by_cases hij : i = j
  all_goals first
    | subst j
      by_cases hi : i = l <;> simp [vecMulVec_apply, hi]
    | simp [Matrix.one_apply_ne hij, vecMulVec_apply, Pi.single_apply, mul_ite, hij]
      grind

private theorem left (hf : RamifiedSection π 1 χ f) (l : Fin n)
    {x z : O} (hx : x*z = 1) (y : O) (M : Block n O) :
    f ((fromBlocks (scaleAt l x) (shiftAt l y) 0 (scaleAt l z) * M).map (algebraMap O F)) =
      χ (algebraMap O F z) * f (M.map (algebraMap O F)) := by
  have hP := SymplecticGroup.map_mem (parab_mem l hx y) (algebraMap O F)
  simp only [Matrix.map_mul, fromBlocks_map, Matrix.map_zero _ (map_zero _)] at hP ⊢
  rw [hf.2.1 _ _ _ hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_scaleAt]

private theorem right (hf : RamifiedSection π 1 χ f) (l : Fin n)
    (y : O) (M : Block n O) :
    f ((M * fromBlocks (scaleAt l 1) (shiftAt l y) 0 (scaleAt l 1)).map (algebraMap O F)) =
      f (M.map (algebraMap O F)) := by
  rw [Matrix.map_mul, hf.2.2 _ _ _ _ (parab_mem l (one_mul 1) y) (by simp),
    det_scaleAt, map_one, hf.char_one, one_mul]

theorem head (hf : RamifiedSection π 1 χ f) (i : Fin (n+1))
    (l : Fin n) (hl : l.val + i.val + 1 = n) (b : O) :
    f ((weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) b).map (algebraMap O F)) =
      f ((weyl O (⟨i.val+1, by omega⟩ : Fin (n+1))).map (algebraMap O F)) := by
  let t := (⟨i.val+1, by omega⟩ : Fin (n+1))
  have he : weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) b =
      fromBlocks (scaleAt l 1) (shiftAt l b) 0 (scaleAt l 1) * weyl O t := by
    simp only [coord, weyl, scaleAt, shiftAt, fromBlocks_multiply, fromBlocks_inj,
      ← diagonal_one, ← diagonal_zero, diagonal_mul_diagonal, diagonal_add, diagonal_neg,
      diagonal_sub, diagonal_eq_diagonal_iff, t]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j <;> by_cases h : j = l
    all_goals first
      | subst j
        simp [show l.val+i.val < n by omega, show ¬l.val+(i.val+1) < n by omega]
      | simp [h, show j.val+(i.val+1) < n ↔ j.val+i.val < n by omega]
  rw [he, left hf l (one_mul 1), map_one, hf.char_one, one_mul]

theorem tail_zero (hf : RamifiedSection π 1 χ f) (i : Fin (n+1))
    (l : Fin n) (hl : l.val + i.val = n) :
    f ((weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) 0).map (algebraMap O F)) =
      χ (-1) * f ((weyl O (⟨i.val-1, by omega⟩ : Fin (n+1))).map (algebraMap O F)) := by
  let t := (⟨i.val-1, by omega⟩ : Fin (n+1))
  have he : weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) 0 =
      fromBlocks (scaleAt l (-1)) (shiftAt l 0) 0 (scaleAt l (-1)) * weyl O t := by
    simp only [coord, weyl, scaleAt, shiftAt, fromBlocks_multiply, fromBlocks_inj,
      ← diagonal_one, ← diagonal_zero, diagonal_mul_diagonal, diagonal_add, diagonal_neg,
      diagonal_sub, diagonal_eq_diagonal_iff, t]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j <;> by_cases h : j = l
    all_goals first
      | subst j
        simp [hl, show l.val+(i.val-1) < n by omega]
      | simp [h, show j.val+(i.val-1) < n ↔ j.val+i.val < n by omega]
  rw [he, left hf l (show (-1:O) * (-1) = 1 by simp), map_neg, map_one]

theorem tail_unit (hf : RamifiedSection π 1 χ f) (i : Fin (n+1))
    (l : Fin n) (hl : l.val + i.val = n) {b : O} (hb : IsUnit b) :
    f ((weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) b).map (algebraMap O F)) =
      χ (algebraMap O F b) * f ((weyl O i).map (algebraMap O F)) := by
  obtain ⟨u,rfl⟩ := hb
  have he : weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) (u:O) =
      fromBlocks (scaleAt l (↑u⁻¹ : O)) (shiftAt l (-1)) 0 (scaleAt l (u : O)) *
        (weyl O i * fromBlocks (scaleAt l 1) (shiftAt l (-(↑u⁻¹ : O))) 0 (scaleAt l 1)) := by
    simp only [coord, weyl, scaleAt, shiftAt, fromBlocks_multiply, fromBlocks_inj,
      ← diagonal_one, ← diagonal_zero, diagonal_mul_diagonal, diagonal_add, diagonal_neg,
      diagonal_sub, diagonal_eq_diagonal_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j <;> by_cases h : j = l
    all_goals first
      | subst j
        simp [hl]
      | simp [h]
  rw [he, left hf l u.inv_mul, right hf]

end Adjacent
end RamifiedSiegelSeries.Local

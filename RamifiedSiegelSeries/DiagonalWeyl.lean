module

public import RamifiedSiegelSeries.StandardSection

/-! # Partial Weyl representatives over arbitrary commutative rings -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O : Type*} [CommRing O]

theorem weyl_symplectic (R : Type*) [CommRing R] (t : Fin (n+1)) :
    weyl R t ∈ symplecticGroup (Fin n) R := by
  let E := diagonal (fun i : Fin n => if i.val + t.val < n then (0:R) else 1)
  have hE : E * E = E := by
    unfold E
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split <;> simp
  have ht : Eᵀ = E := diagonal_transpose _
  change fromBlocks (1-E) (-E) E (1-E) ∈ symplecticGroup (Fin n) R
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp [transpose_sub, transpose_neg, ht, Matrix.sub_mul, Matrix.mul_sub, hE]

theorem weyl_map (F : Type*) [Field F] [Algebra O F] (t : Fin (n+1)) :
    (weyl O t).map (algebraMap O F) = weyl F t := by
  unfold weyl
  dsimp only
  have h (M : Matrix (Fin n) (Fin n) O) :
      (1 - M).map (algebraMap O F) = 1 - M.map (algebraMap O F) := by
    rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply]
  have hn (M : Matrix (Fin n) (Fin n) O) :
      (-M).map (algebraMap O F) = -M.map (algebraMap O F) :=
    map_neg (algebraMap O F).mapMatrix M
  simp only [fromBlocks_map, h, hn, diagonal_map (map_zero (algebraMap O F)), apply_ite,
    map_zero, map_one]

end RamifiedSiegelSeries.Local

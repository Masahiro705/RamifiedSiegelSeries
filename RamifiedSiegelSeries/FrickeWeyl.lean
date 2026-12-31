module

public import RamifiedSiegelSeries.FrickeLevel

/-! # Fricke transform on the standard basis

The partial Weyl element is sent to the complementary coordinates.
Reversing their order on both sides brings them back to the standard
representatives. The two permutation characters cancel.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {O F R : Type*} [CommRing R] [CommRing O] [Field F] [Algebra O F]
    {π : O} {n : ℕ} {χ : F → ℂ} {f : Block n F → ℂ}

private def revMat (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.rev = j then 1 else 0

private theorem revMat_mul (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (revMat R n * M) i j = M i.rev j := by
  simp [revMat, Matrix.mul_apply, ite_mul]

private theorem mul_revMat (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * revMat R n) i j = M i j.rev := by
  have h (k : Fin n) : k.rev = j ↔ k = j.rev :=
    ⟨fun e => by rw [← e, Fin.rev_rev], fun e => by rw [e, Fin.rev_rev]⟩
  simp [revMat, Matrix.mul_apply, mul_ite, h]

private theorem revMat_sq (R : Type*) [CommRing R] (n : ℕ) :
    revMat R n * revMat R n = 1 := by
  ext i j
  rw [revMat_mul]
  simp [revMat, Matrix.one_apply]

private theorem revMat_mem (R : Type*) [CommRing R] (n : ℕ) :
    fromBlocks (revMat R n) 0 0 (revMat R n) ∈ symplecticGroup (Fin n) R := by
  have h : (revMat R n)ᵀ = revMat R n := by
    ext i j
    have he : j.rev = i ↔ i.rev = j :=
      ⟨fun e => by rw [← e, Fin.rev_rev], fun e => by rw [← e, Fin.rev_rev]⟩
    simp [revMat, he]
  simp [SymplecticGroup.fromBlocks_mem_iff, h, revMat_sq]

private def revLevi (R : Type*) [CommRing R] (n : ℕ) : Block n R :=
  fromBlocks (revMat R n) 0 0 (revMat R n)

private theorem revLevi_map (F : Type*) [Field F] [Algebra O F] (n : ℕ) :
    (revLevi O n).map (algebraMap O F) = revLevi F n := by
  have h : (revMat O n).map (algebraMap O F) = revMat F n := by
    ext i j
    simp [revMat,apply_ite (algebraMap O F)]
  simp [revLevi,fromBlocks_map,h]

private theorem revLevi_weyl (R : Type*) [CommRing R] (t : Fin (n+1)) :
    revLevi R n * weyl R t.rev * revLevi R n =
      let J := diagonal (fun i : Fin n => if i.val + t.val < n then (0:R) else 1)
      fromBlocks J (-(1-J)) (1-J) J := by
  let J := diagonal (fun i : Fin n => if i.val + t.val < n then (0:R) else 1)
  let K := diagonal (fun i : Fin n => if i.val + t.rev.val < n then (0:R) else 1)
  have h : revMat R n * K * revMat R n = 1-J := by
    ext i j
    rw [mul_revMat, revMat_mul]
    by_cases hij : i = j
    · subst j
      have hi : ¬ i.rev.val + t.rev.val < n ↔ i.val+t.val < n := by
        simp only [Fin.val_rev]; omega
      simp only [K, J, diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq]
      split_ifs <;> simp <;> tauto
    · have hij' : i.rev ≠ j.rev := fun h => hij (by rw [← Fin.rev_rev i,h,Fin.rev_rev])
      simp [J,K,hij,hij']
  change revLevi R n * fromBlocks (1-K) (-K) K (1-K) * revLevi R n =
    fromBlocks J (-(1-J)) (1-J) J
  simp [revLevi,fromBlocks_multiply, Matrix.mul_sub, Matrix.sub_mul, revMat_sq, h]

private theorem similitude_weyl_long (u : Fˣ) (t : Fin (n+1)) :
    similitude u (weyl F t) * weyl F (Fin.last n) =
      fromBlocks (partialUnit (-u⁻¹)⁻¹ t) 0 0 (partialUnit (-u⁻¹) t) *
        (revLevi F n * weyl F t.rev * revLevi F n) := by
  let J := diagonal (fun i : Fin n => if i.val + t.val < n then (0:F) else 1)
  have h (v : Fˣ) : partialUnit v t * J = (v:F) • J := by
    unfold J partialUnit
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply]
    split_ifs <;> simp
  have e (v : Fˣ) : partialUnit v t * (1-J) = 1-J := by
    rw [Matrix.mul_sub, Matrix.mul_one, h]
    ext i j
    simp [J,partialUnit,diagonal_apply,Matrix.one_apply]
    split_ifs <;> simp
  rw [revLevi_weyl,long_weyl]
  change similitude u (fromBlocks (1-J) (-J) J (1-J)) * fromBlocks 0 (-1) 1 0 =
    _ * fromBlocks J (-(1-J)) (1-J) J
  simp [similitude_blocks, fromBlocks_multiply, e, h]
  rw [← neg_sub (1:Matrix (Fin n) (Fin n) F) J, Matrix.mul_neg, e]

theorem RamifiedSection.fricke_weyl (hf : RamifiedSection π 1 χ f)
    (hχ : TameQuadratic π χ) (u : Fˣ) (t : Fin (n+1)) :
    weylValue O (Local.fricke u f) t = χ (-(↑u⁻¹:F))^t.val * weylValue O f t.rev := by
  have h : χ (revMat F n).det * χ (algebraMap O F (revMat O n).det) = 1 := by
    have he : (revMat O n).map (algebraMap O F) = revMat F n := by
      ext i j
      simp [revMat,apply_ite (algebraMap O F)]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, he, ← hχ.1, ← det_mul, revMat_sq,
      det_one, hf.char_one]
  rw [weylValue, weylValue, Local.fricke, weyl_map, weyl_map, similitude_weyl_long,
    hf.2.1 _ _ _ (partialUnit_mem _ _), partialUnit_det, hχ.map_pow, Units.val_neg]
  congr 1
  rw [Matrix.mul_assoc]
  change f (fromBlocks (revMat F n) 0 0 (revMat F n) * _) = _
  rw [hf.2.1 _ _ _ (revMat_mem F n), ← revLevi_map (O := O) F n, revLevi,
    hf.2.2 _ _ _ _ (revMat_mem O n) (by simp), ← mul_assoc,h,one_mul]

end RamifiedSiegelSeries.Local

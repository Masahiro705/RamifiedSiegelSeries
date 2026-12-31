module

public import RamifiedSiegelSeries.Hecke

/-!
# Principal congruence cosets of the Hecke operator

A principal symplectic matrix has invertible lower-right block D.
The symmetric matrix BD⁻¹ is divisible by π, so its reduction modulo
π³ gives a unique digit. This gives a permutation for every left
translation by a principal matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O : Type*} [CommRing O] {π : O}
    {A B C D : Matrix (Fin n) (Fin n) O} {k : Block n O}

def heckeUpper (π : O) (X : Sym n (Level π 2)) : Block n O :=
  fromBlocks 1 (heckeDigit π X).val 0 1

def heckeUpperNeg (π : O) (X : Sym n (Level π 2)) : Block n O :=
  fromBlocks 1 (-(heckeDigit π X).val) 0 1

theorem heckeUpper_sp (π : O) (X : Sym n (Level π 2)) :
    heckeUpper π X ∈ symplecticGroup (Fin n) O := upper_symplectic (heckeDigit π X)

theorem heckeUpperNeg_sp (π : O) (X : Sym n (Level π 2)) :
    heckeUpperNeg π X ∈ symplecticGroup (Fin n) O :=
  upper_symplectic ⟨_, (heckeDigit π X).property.neg⟩

theorem heckeUpper_cancel (π : O) (X : Sym n (Level π 2)) :
    heckeUpper π X * heckeUpperNeg π X = 1 := by
  simp [heckeUpper, heckeUpperNeg, fromBlocks_multiply]

theorem heckeDigit_zero (π : O) (X : Sym n (Level π 2)) :
    (residue π 1).mapMatrix (heckeDigit π X).val = 0 := by
  refine Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr ?_
  rw [pow_one]
  exact dvd_mul_right _ _

theorem heckeUpper_principal (π : O) (X : Sym n (Level π 2)) :
    (residue π 1).mapMatrix (heckeUpper π X) = 1 := by
  rw [heckeUpper, principal_blocks]
  simp only [map_one, heckeDigit_zero, map_zero, and_self]

theorem heckeUpperNeg_principal (π : O) (X : Sym n (Level π 2)) :
    (residue π 1).mapMatrix (heckeUpperNeg π X) = 1 := by
  rw [heckeUpperNeg, principal_blocks]
  simp only [map_one, map_neg, heckeDigit_zero, neg_zero, map_zero, and_self]

theorem principal_unit_block [IsLocalRing O] (hp : Irreducible π)
    (h : (residue π 1).mapMatrix A = 1) : IsUnit A := by
  apply principal_isUnit hp.not_isUnit (by decide : 0 < 1)
  rw [← map_one (residue π 1).mapMatrix] at h
  exact fun i j => (residue_eq_iff _ _ _ _).mp (congrArg (fun M => M i j) h)

theorem upper_fraction_symm (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hd : IsUnit D) : IsSymm (B * D⁻¹) := by
  apply (isUnit_transpose D).mpr hd |>.mul_left_cancel
  apply hd.mul_right_cancel
  rw [transpose_mul, ← Matrix.mul_assoc, ← transpose_mul D⁻¹, nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp hd), transpose_one, Matrix.one_mul,
    Matrix.mul_assoc Dᵀ, Matrix.mul_assoc B, nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp hd), Matrix.mul_one]
  exact (SymplecticGroup.fromBlocks_mem_iff.mp hk).2.1

variable [IsDomain O]

theorem heckeDigit_approximate (hp : Irreducible π) (V : Sym n O)
    (hv : (residue π 1).mapMatrix V.val = 0) :
    ∃ X : Sym n (Level π 2), (residue π 3).mapMatrix V.val =
      (residue π 3).mapMatrix (heckeDigit π X).val := by
  have h (i j : Fin n) : π ∣ V.val i j := by
    simpa only [pow_one] using (residue_zero_iff π 1 (V.val i j)).mp
      (congrArg (fun M => M i j) hv)
  choose W hW using h
  let T : Sym n O := ⟨Matrix.of W, IsSymm.ext fun i j => mul_left_cancel₀ hp.ne_zero
      ((hW j i).symm.trans ((V.property.apply i j).trans (hW i j)))⟩
  let X := reduceSym π 2 T
  refine ⟨X, Matrix.ext fun i j => (residue_eq_iff _ _ _ _).mpr ?_⟩
  have hd : π^2 ∣ W i j - (symRep π 2 X).val i j :=
    (residue_eq_iff _ _ _ _).mp (congrArg (fun U : Sym n (Level π 2) => U.val i j)
      (reduceSym_symRep π 2 X).symm)
  change π^3 ∣ V.val i j - π * (symRep π 2 X).val i j
  rw [hW, ← mul_sub, pow_succ']
  exact mul_dvd_mul_left _ hd

theorem heckeDigit_injective (hp : Irreducible π) {X Y : Sym n (Level π 2)}
    (he : (residue π 3).mapMatrix (heckeDigit π X).val =
      (residue π 3).mapMatrix (heckeDigit π Y).val) : X = Y := by
  rw [← reduceSym_symRep π 2 X, ← reduceSym_symRep π 2 Y]
  refine Subtype.ext (Matrix.ext fun i j => (residue_eq_iff _ _ _ _).mpr ?_)
  have hd : π^3 ∣ π * (symRep π 2 X).val i j - π * (symRep π 2 Y).val i j :=
    (residue_eq_iff _ _ _ _).mp (congrArg (fun M => M i j) he)
  rw [← mul_sub, pow_succ'] at hd
  exact (mul_dvd_mul_iff_left hp.ne_zero).mp hd

variable [IsLocalRing O]

theorem heckeCoset_exists (hp : Irreducible π) (hk : k ∈ symplecticGroup (Fin n) O)
    (h1 : (residue π 1).mapMatrix k = 1) :
    ∃ Y : Sym n (Level π 2),
      (residue π 3).mapMatrix (heckeUpperNeg π Y * k).toBlocks₁₂ = 0 := by
  rw [← fromBlocks_toBlocks k] at hk h1 ⊢
  obtain ⟨_,hb,_,hd⟩ := principal_blocks.mp h1
  have hu := principal_unit_block hp hd
  let V : Sym n O := ⟨_, upper_fraction_symm hk hu⟩
  have hv : (residue π 1).mapMatrix V.val = 0 := by
    change (residue π 1).mapMatrix (k.toBlocks₁₂ * k.toBlocks₂₂⁻¹) = 0
    rw [map_mul, hb, Matrix.zero_mul]
  obtain ⟨Y,hY⟩ := heckeDigit_approximate hp V hv
  refine ⟨Y,?_⟩
  have he : V.val * k.toBlocks₂₂ = k.toBlocks₁₂ := by
    dsimp [V]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
  rw [heckeUpperNeg, fromBlocks_multiply, toBlocks_fromBlocks₁₂, Matrix.one_mul, Matrix.neg_mul,
    ← sub_eq_add_neg, map_sub, map_mul, ← hY, ← map_mul, he, sub_self]

theorem heckeCoset_injective (hp : Irreducible π) (h1 : (residue π 1).mapMatrix k = 1)
    {X Z : Sym n (Level π 2)}
    (hx : (residue π 3).mapMatrix (k * heckeUpper π X).toBlocks₁₂ = 0)
    (hz : (residue π 3).mapMatrix (k * heckeUpper π Z).toBlocks₁₂ = 0) : X = Z := by
  rw [← fromBlocks_toBlocks k] at h1 hx hz
  have hu := principal_unit_block hp (principal_blocks.mp h1).1
  apply heckeDigit_injective hp
  apply (hu.map ((residue π 3).mapMatrix)).mul_left_cancel
  simp only [heckeUpper, fromBlocks_multiply, toBlocks_fromBlocks₁₂, Matrix.mul_one,
    map_add, map_mul] at hx hz
  exact add_right_cancel (hx.trans hz.symm)

end RamifiedSiegelSeries.Local

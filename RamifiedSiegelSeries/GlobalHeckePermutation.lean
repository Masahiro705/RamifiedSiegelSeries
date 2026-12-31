module

public import RamifiedSiegelSeries.GlobalHeckeDual

/-!
# The action of the local level group on the global digits

Mod π the matrix (A,B;C,D) has C = 0 and AᵀD = I. With the sign
convention for the symplectic adjoint, the permutation of the upper
digits is S ↦ ASAᵀ − BD⁻¹.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n p : ℕ} {O : Type*} [CommRing O]
    {π : O} (e : ZMod p ≃+* Level π 1) {A B C D : Matrix (Fin n) (Fin n) O}

def digitMap : O →+* ZMod p := e.symm.toRingHom.comp (residue π 1)

theorem digitMap_zero (x : O) : digitMap e x = 0 ↔ π ∣ x := by
  change e.symm (residue π 1 x) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective,residue_zero_iff,pow_one]

theorem digitMap_negLift [NeZero p] (S : Sym n (ZMod p)) :
    (digitMap e).mapMatrix (negLift O S).val = -S.val := by
  ext i j
  change digitMap e (-(((S.val i j).val : ℤ) : O)) = -(S.val i j)
  rw [map_neg,Int.cast_natCast,map_natCast,ZMod.natCast_zmod_val]

def digitUpper (O : Type*) [CommRing O] (S : Sym n (ZMod p)) : Block n O :=
  fromBlocks 1 (negLift O S).val 0 1

def digitOpposite (O : Type*) [CommRing O] (S : Sym n (ZMod p)) : Block n O :=
  fromBlocks 1 (-(negLift O S).val) 0 1

theorem digitUpper_mem (O : Type*) [CommRing O] (S : Sym n (ZMod p)) :
    digitUpper O S ∈ symplecticGroup (Fin n) O :=
  upper_symplectic (negLift O S)

theorem digitOpposite_mem (O : Type*) [CommRing O] (S : Sym n (ZMod p)) :
    digitOpposite O S ∈ symplecticGroup (Fin n) O :=
  upper_symplectic ⟨_,(negLift O S).property.neg⟩

theorem digit_cancel (O : Type*) [CommRing O] (S : Sym n (ZMod p)) :
    digitUpper O S * digitOpposite O S = 1 := by
  simp [digitUpper,digitOpposite,fromBlocks_multiply]

variable [IsLocalRing O]

theorem level_permutation [NeZero p] (hp : Irreducible π)
    (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ∣ C i j) :
    ∃ E : Equiv.Perm (Sym n (ZMod p)), ∀ S,
      (digitMap e).mapMatrix (digitOpposite O (E S) *
        (fromBlocks A B C D * digitUpper O S)).toBlocks₁₂ = 0 := by
  let r : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) (ZMod p) :=
    (digitMap e).mapMatrix
  have hC : r C = 0 := Matrix.ext fun i j => (digitMap_zero e _).mpr (hc i j)
  have hD : (r A)ᵀ * r D = 1 := by
    have h := congrArg r (SymplecticGroup.fromBlocks_mem_iff.mp hk).2.2
    rw [map_sub,map_mul,map_mul,show r Cᵀ = (r C)ᵀ from rfl,hC,transpose_zero,
      Matrix.zero_mul,sub_zero,map_one] at h
    exact h
  obtain ⟨ha,hd⟩ := long_level_units hp.not_isUnit hk hc 0
  rw [Matrix.zero_mul,add_zero] at ha
  let V : Sym n (ZMod p) :=
    ⟨r (B*D⁻¹),(upper_fraction_symm hk ((isUnit_iff_isUnit_det D).mpr hd)).map _⟩
  have hV : V.val * r D = r B := by
    change r (B*D⁻¹) * r D = r B
    rw [← map_mul,Matrix.mul_assoc,nonsing_inv_mul _ hd,Matrix.mul_one]
  let f := fun S : Sym n (ZMod p) =>
    (⟨(congruence (r A) S).val - V.val,(congruence (r A) S).property.sub V.property⟩ :
      Sym n (ZMod p))
  have hf : Function.Injective f := by
    intro S T h
    apply congruence_injective (ha.map r)
    have he : (congruence (r A) S).val - V.val = (congruence (r A) T).val - V.val :=
      congrArg Subtype.val h
    exact Subtype.ext (sub_left_injective he)
  refine ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,fun S => ?_⟩
  have he : (f S).val * r D = r A * S.val - r B := by
    change (r A * S.val * (r A)ᵀ - V.val) * r D = _
    rw [Matrix.sub_mul,hV,Matrix.mul_assoc,hD,Matrix.mul_one]
  have hmap := digitMap_negLift (n := n) e
  change r (digitOpposite O (f S) * (fromBlocks A B C D * digitUpper O S)).toBlocks₁₂ = 0
  rw [digitUpper,digitOpposite,fromBlocks_multiply,fromBlocks_multiply,toBlocks_fromBlocks₁₂]
  simp only [Matrix.mul_one,Matrix.one_mul,map_add,map_mul,map_neg,hC,Matrix.zero_mul,
    neg_zero,zero_add,show ∀ T : Sym n (ZMod p), r (negLift O T).val = -T.val from hmap,neg_neg,
    he, Matrix.mul_neg]
  abel

end RamifiedSiegelSeries.GlobalHecke

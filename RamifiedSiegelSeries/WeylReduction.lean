module

public import RamifiedSiegelSeries.LongLevel

/-! # Reduction of integral representatives of Siegel double cosets

When both representatives are integral symplectic, the left factor
connecting them is automatically integral. Reduction modulo π then
recovers the dimension of the Weyl stratum from the bottom left block.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

theorem integral_parabolic [IsFractionRing O F] {G H : Block n O}
    (hg : G ∈ symplecticGroup (Fin n) O) (hh : H ∈ symplecticGroup (Fin n) O)
    {P Q D : Matrix (Fin n) (Fin n) F}
    (he : G.map (algebraMap O F) = fromBlocks P Q 0 D * H.map (algebraMap O F)) :
    ∃ A B E : Matrix (Fin n) (Fin n) O, fromBlocks A B 0 E ∈ symplecticGroup (Fin n) O ∧
      G = fromBlocks A B 0 E * H ∧ (fromBlocks A B 0 E).map (algebraMap O F) = fromBlocks P Q 0 D := by
  have hi := SymplecticGroup.symplectic_det hh
  let U := G * H⁻¹
  have hu : U ∈ symplecticGroup (Fin n) O := mul_mem hg (long_inv_mem hh)
  have hm : U.map (algebraMap O F) = fromBlocks P Q 0 D := by
    unfold U
    rw [Matrix.map_mul, he, Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv H hi,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have he' : G = U * H := by
    unfold U
    rw [Matrix.mul_assoc, nonsing_inv_mul H hi, Matrix.mul_one]
  have hz : U.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun i j => IsFractionRing.injective O F ?_
    rw [Matrix.zero_apply, map_zero]
    exact congrArg (fun X : Block n F => X (Sum.inr i) (Sum.inl j)) hm
  refine ⟨U.toBlocks₁₁, U.toBlocks₁₂, U.toBlocks₂₂, ?_⟩
  rw [← hz, fromBlocks_toBlocks]
  exact ⟨hu, he', hm⟩

theorem weyl_bottom_rank (F : Type*) [Field F] (t : Fin (n+1)) :
    (weyl F t).toBlocks₂₁.rank = t.val := by
  classical
  let p (i : Fin n) : F := if i.val + t.val < n then 0 else 1
  have he (i : Fin n) : p i ≠ 0 ↔ n ≤ i.val + t.val := by
    unfold p
    split <;> simp_all
  let e : {i // p i ≠ 0} ≃ Fin t.val := {
    toFun := fun i => ⟨i.val.val + t.val - n, by have hi := (he i.val).mp i.property; omega⟩
    invFun := fun j => ⟨⟨n - t.val + j.val, by omega⟩, (he _).mpr (by simp; omega)⟩
    left_inv := by
      intro i
      have hi := (he i.val).mp i.property
      apply Subtype.ext
      apply Fin.ext
      dsimp
      omega
    right_inv := by intro i; apply Fin.ext; dsimp; omega }
  change (diagonal p).rank = _
  rw [rank_diagonal, Fintype.card_congr e, Fintype.card_fin]

omit [Algebra O F] in
theorem reduce_weyl (φ : O →+* F) (t : Fin (n+1)) :
    (weyl O t).toBlocks₂₁.map φ = (weyl F t).toBlocks₂₁ := by
  ext i j
  simp [weyl, diagonal_apply, apply_ite φ]

theorem reduced_lower_left {A B E a b c d : Matrix (Fin n) (Fin n) O}
    (t : Fin (n+1)) (hc : ∀ i j, π ∣ c i j) :
    ((fromBlocks A B 0 E * (weyl O t * fromBlocks a b c d)).toBlocks₂₁).map (residue π 1) =
      E.map (residue π 1) * ((weyl O t).toBlocks₂₁.map (residue π 1) * a.map (residue π 1)) := by
  have hz : c.map (residue π 1) = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.zero_apply, residue_zero_iff, pow_one]
    exact hc i j
  rw [← fromBlocks_toBlocks (weyl O t), fromBlocks_multiply, fromBlocks_multiply]
  change (residue π 1).mapMatrix c = 0 at hz
  simp only [toBlocks_fromBlocks₂₁, Matrix.zero_mul, zero_add, ← RingHom.mapMatrix_apply,
    map_add, map_mul, hz, Matrix.mul_zero, add_zero]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.LongRow

/-!
# The right level law for the long Weyl section

For a right level element with blocks a,b,c,d and an integral matrix M,
the identity (a + M c)ᵗ d ≡ 1 modulo π controls both the denominator
and the character of the transformed bottom row.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {a b c d : Matrix (Fin n) (Fin n) O}

theorem long_level_det (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ∣ c i j) (M : Matrix (Fin n) (Fin n) O) :
    π ∣ (a + M*c).det * d.det - 1 := by
  have hd (i j) : π^1 ∣ ((a+M*c)ᵀ * d) i j - (1 : Matrix (Fin n) (Fin n) O) i j := by
    rw [pow_one, ← (SymplecticGroup.fromBlocks_mem_iff.mp hk).2.2, transpose_add,
      transpose_mul, Matrix.add_mul, Matrix.add_apply, Matrix.sub_apply]
    have h (x y z : O) : x + y - (x - z) = y + z := by
      rw [sub_eq_iff_eq_add, add_assoc, add_sub_cancel, add_comm]
    rw [h, Matrix.mul_assoc, ← Matrix.add_apply, ← Matrix.mul_add,
      Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hc k i) _
  have e := det_principal hd
  rwa [pow_one, det_mul, det_transpose] at e

variable [IsLocalRing O]

theorem long_level_units (hnu : ¬ IsUnit π)
    (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ∣ c i j) (M : Matrix (Fin n) (Fin n) O) :
    IsUnit (a + M*c) ∧ IsUnit d.det := by
  have hd := long_level_det hk hc M
  let z := (a + M*c).det * d.det
  have hz := IsLocalRing.isUnit_or_isUnit_of_add_one
    (show z + -(z - 1) = 1 by rw [← sub_eq_add_neg, sub_sub_cancel])
  have hu : IsUnit ((a + M*c).det * d.det) :=
    hz.resolve_right (fun h => hnu (isUnit_of_dvd_unit (dvd_neg.mpr hd) h))
  exact ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_of_dvd_unit (dvd_mul_right _ _) hu),
    isUnit_of_dvd_unit (dvd_mul_left _ _) hu⟩

theorem long_level_character (hnu : ¬ IsUnit π)
    (hm : UnitParameter O χ)
    (htr : ∀ x : O, π ∣ x-1 → χ (algebraMap O F x) = 1)
    (hq : ∀ x : O, IsUnit x → χ (algebraMap O F x)^2 = 1)
    (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ∣ c i j) (M : Matrix (Fin n) (Fin n) O) :
    χ (algebraMap O F (a + M*c).det) = χ (algebraMap O F d.det) := by
  have he := htr _ (long_level_det hk hc M)
  rw [map_mul, hm.1] at he
  have hu := hq _ (long_level_units hnu hk hc M).2
  rw [sq] at hu
  exact (mul_one _).symm.trans <| by rw [← hu, ← mul_assoc, he, one_mul]

omit [IsLocalRing O] in
theorem long_right_blocks {g : Block n F} {M : Matrix (Fin n) (Fin n) O}
    (hg : g.toBlocks₂₂ = g.toBlocks₂₁ * M.map (algebraMap O F))
    (a b c d : Matrix (Fin n) (Fin n) O) :
    (g * (fromBlocks a b c d).map (algebraMap O F)).toBlocks₂₁ =
      g.toBlocks₂₁ * (a + M*c).map (algebraMap O F) ∧
    (g * (fromBlocks a b c d).map (algebraMap O F)).toBlocks₂₂ =
      g.toBlocks₂₁ * (b + M*d).map (algebraMap O F) := by
  have ha (L K : Matrix (Fin n) (Fin n) O) :
      (L+K).map (algebraMap O F) = L.map (algebraMap O F) + K.map (algebraMap O F) :=
    map_add (algebraMap O F).mapMatrix _ _
  rw [← fromBlocks_toBlocks g, fromBlocks_map, fromBlocks_multiply]
  simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, hg, ha, Matrix.map_mul,
    Matrix.mul_add, Matrix.mul_assoc, and_self]

theorem LongRow.right (hnu : ¬ IsUnit π) {g : Block n F} (hg : LongRow O g)
    (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ∣ c i j) :
    LongRow O (g * (fromBlocks a b c d).map (algebraMap O F)) := by
  obtain ⟨hsp, hu, M, hM⟩ := hg
  obtain ⟨he, he'⟩ := long_right_blocks hM a b c d
  have hi := (long_level_units hnu hk hc M).1
  refine ⟨mul_mem hsp (SymplecticGroup.map_mem hk _), he.symm ▸
    hu.mul (hi.map (algebraMap O F).mapMatrix), (a + M*c)⁻¹ * (b + M*d), ?_⟩
  rw [he', he, Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hi), Matrix.one_mul]

theorem longSection_right (hnu : ¬ IsUnit π)
    (hm : UnitParameter O χ)
    (htr : ∀ x : O, π ∣ x-1 → χ (algebraMap O F x) = 1)
    (hq : ∀ x : O, IsUnit x → χ (algebraMap O F x)^2 = 1)
    (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ∣ c i j) (g : Block n F) :
    longSection O χ (g * (fromBlocks a b c d).map (algebraMap O F)) =
      χ (algebraMap O F d.det) * longSection O χ g := by
  by_cases hg : LongRow O g
  · rw [longSection, ite_eq_left (hg.right hnu hk hc), longSection, ite_eq_left hg]
    obtain ⟨M, hM⟩ := hg.2.2
    rw [(long_right_blocks hM a b c d).1, det_mul, hm.1, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, long_level_character hnu hm htr hq hk hc, mul_comm]
  · have hn : ¬LongRow O (g * (fromBlocks a b c d).map (algebraMap O F)) := by
      intro h
      have hi := long_inv_mem hk
      rw [long_block_inv hk] at hi
      have hr := h.right hnu hi (fun i j => dvd_neg.mpr (hc j i))
      rw [Matrix.mul_assoc, ← Matrix.map_mul, ← long_block_inv hk,
        mul_nonsing_inv _ (SymplecticGroup.symplectic_det hk),
        ← RingHom.mapMatrix_apply, map_one, Matrix.mul_one] at hr
      exact hg hr
    rw [longSection, ite_eq_right hn, longSection, ite_eq_right hg, mul_zero]

end RamifiedSiegelSeries.Local

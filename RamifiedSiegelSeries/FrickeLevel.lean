module

public import RamifiedSiegelSeries.WeylScale

/-! # The Fricke transform preserves the ramified section space

The similitude with multiplier π and the long Weyl element together
normalize the level. They exchange the two diagonal blocks, so the
quadratic character on the level subgroup is unchanged.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}
    {χ : F → ℂ} {f : Block n F → ℂ}

/-- The Fricke transform of a function on the symplectic group. -/
def fricke (u : Fˣ) (f : Block n F → ℂ) (g : Block n F) : ℂ :=
  f (similitude u g * weyl F (Fin.last n))

private theorem level_shift [IsDomain O] (hp : π ≠ 0)
    {a b c d : Matrix (Fin n) (Fin n) O}
    (h : fromBlocks a b (π • c) d ∈ symplecticGroup (Fin n) O) :
    fromBlocks d (-c) (-(π • b)) a ∈ symplecticGroup (Fin n) O := by
  obtain ⟨h₁,h₂,h₃⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul] at h₁
  have e : aᵀ * c = cᵀ * a := by
    refine Matrix.ext fun i j => mul_left_cancel₀ hp ?_
    exact congrArg (fun M => M i j) h₁
  have e' := congrArg transpose h₃
  simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_one, Matrix.mul_smul] at e'
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp only [Matrix.mul_neg, transpose_neg, transpose_smul, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, neg_neg, h₂, e, e', and_self]

private theorem shift_identity {u : Fˣ} (hu : (u:F) = algebraMap O F π)
    (a b c d : Matrix (Fin n) (Fin n) O) :
    similitude u ((fromBlocks a b (π • c) d).map (algebraMap O F)) * weyl F (Fin.last n) =
      weyl F (Fin.last n) * (fromBlocks d (-c) (-(π • b)) a).map (algebraMap O F) := by
  have h (M : Matrix (Fin n) (Fin n) O) : (-M).map (algebraMap O F) =
      -(M.map (algebraMap O F)) := map_neg (algebraMap O F).mapMatrix M
  simp [fromBlocks_map, similitude_blocks, long_weyl, fromBlocks_multiply,
    h, map_smul_algebra, ← hu, smul_smul]

theorem RamifiedSection.fricke [IsDomain O] [IsLocalRing O]
    (hf : RamifiedSection π 1 χ f) (hp : Irreducible π) (hχ : TameQuadratic π χ)
    {u : Fˣ} (hu : (u:F) = algebraMap O F π) :
    RamifiedSection π 1 χ (Local.fricke u f) := by
  refine ⟨hf.1, ?_, ?_⟩
  · intro a b d h g
    have h' := similitude_mem u h
    rw [similitude_blocks, smul_zero] at h'
    rw [Local.fricke, similitude_mul, similitude_blocks, smul_zero, Matrix.mul_assoc,
      hf.2.1 _ _ _ h' _, Local.fricke]
  · intro a b c d h hc g
    simp only [pow_one] at hc
    have he := long_level_character hp.not_isUnit hχ.unitParameter hχ.2.1 hχ.2.2.1 h hc 0
    rw [Matrix.zero_mul, add_zero] at he
    choose C hC using hc
    have H : c = π • Matrix.of C := Matrix.ext hC
    rw [H] at h
    have hd (i j : Fin n) : π ^ 1 ∣ (-(π • b)) i j := by
      rw [pow_one, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    rw [Local.fricke, H, similitude_mul, Matrix.mul_assoc, shift_identity hu,
      ← Matrix.mul_assoc, hf.2.2 _ _ _ _ (level_shift hp.ne_zero h) hd, he, Local.fricke]

end RamifiedSiegelSeries.Local

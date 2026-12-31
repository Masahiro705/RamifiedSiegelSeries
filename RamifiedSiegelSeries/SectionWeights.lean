module

public import RamifiedSiegelSeries.SectionCongruence

/-! # Descent of a Siegel section to compatible finite weights

Regularity of a weight under congruence and under the map between
consecutive levels follows from the transformation laws on block matrices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n c r : ℕ} {O : Type*} [CommRing O] {π : O}
    {F : Type*} [Field F] [Algebra O F] {χ : F → ℂ} {f : Block n F → ℂ}

theorem reduceSym_congruence (π : O) (r : ℕ) (g : Matrix (Fin n) (Fin n) O)
    (S : Sym n O) :
    reduceSym π r (congruence g S) = congruence (reduceMatrix π r g) (reduceSym π r S) := by
  apply Subtype.ext
  change (g * S.val * gᵀ).map (residue π r) =
    g.map (residue π r) * S.val.map (residue π r) * (g.map (residue π r))ᵀ
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map]

theorem fractionSym_congruence (F : Type*) [Field F] [Algebra O F] (π : O) (r : ℕ)
    (g : Matrix (Fin n) (Fin n) O) (S : Sym n O) :
    fractionSym F π r (congruence g S) =
      congruence (g.map (algebraMap O F)) (fractionSym F π r S) := by
  apply Subtype.ext
  simp only [fractionSym, congruence, Matrix.map_mul, transpose_map, Matrix.mul_smul,
    Matrix.smul_mul]

variable [IsDomain O] [IsFractionRing O F]

theorem fractionSym_add_integral (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hπ : π ≠ 0) {S T : Sym n O} (he : reduceSym π r S = reduceSym π r T) :
    ∃ D : Sym n O, (fractionSym F π r S).val =
      (fractionSym F π r T).val + (integralSym F D).val := by
  have hd (i j : Fin n) : π^r ∣ S.val i j - T.val i j :=
    (residue_eq_iff _ _ _ _).mp (congrArg (fun M => M.val i j) he)
  choose d hd using hd
  have hs : (Matrix.of d).IsSymm := by
    refine IsSymm.ext fun i j => mul_left_cancel₀ (pow_ne_zero r hπ) ?_
    rw [Matrix.of_apply, Matrix.of_apply, ← hd, ← hd, S.property.apply i j, T.property.apply i j]
  refine ⟨⟨Matrix.of d, hs⟩, Matrix.ext fun i j => ?_⟩
  have hp : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hπ
  rw [Matrix.add_apply, fractionSym_apply, fractionSym_apply,
    ← sub_eq_iff_eq_add', ← mul_sub, ← map_sub, hd i j, map_mul, map_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ hp)]
  rfl

/-- The two right and open-cell laws needed for stabilization.
They can also be checked on the output of the intertwiner. -/
def CellLaws (π : O) (c : ℕ) (f : Block n F → ℂ) : Prop :=
  (∀ x, ∀ Y : Sym n O, f (x * unipotent (integralSym F Y)) = f x) ∧
  (∀ g : Matrix (Fin n) (Fin n) O, IsUnit g →
    (∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j) →
    ∀ X, f (bigCell (congruence (g.map (algebraMap O F)) X)) = f (bigCell X))

omit [IsDomain O] [IsFractionRing O F] in
theorem IsSiegelSection.cellLaws (h : IsSiegelSection π c χ f) : CellLaws π c f :=
  ⟨h.mul_unipotent, h.congruence⟩

section Cells

theorem CellLaws.sectionWeight_reduce (h : CellLaws π c f)
    (hπ : π ≠ 0) (r : ℕ) (S : Sym n O) :
    sectionWeight π f r (reduceSym π r S) = f (bigCell (fractionSym F π r S)) := by
  -- First replace the chosen lift by S, using right translation invariance.
  obtain ⟨D', hD'⟩ := fractionSym_add_integral F hπ
    (show reduceSym π r (symRep π r (reduceSym π r S)) = reduceSym π r S by simp)
  rw [sectionWeight, ← bigCell_mul_unipotent _ _ _ hD', h.1]

theorem CellLaws.sectionWeight_lift (h : CellLaws π c f)
    (hπ : π ≠ 0) (r : ℕ) (S : Sym n (Level π r)) :
    sectionWeight π f (r+1) (levelLift (timesPi π r) S) = sectionWeight π f r S := by
  let T := symRep π r S
  let U : Sym n O := ⟨π • T.val, T.property.smul _⟩
  have he : reduceSym π (r+1) U = levelLift (timesPi π r) S := by
    have he' : S = reduceSym π r T := (reduceSym_symRep _ _ _).symm
    rw [he']
    rfl
  have hp : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hπ
  have hU : fractionSym F π (r+1) U = fractionSym F π r T := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    simp only [fractionSym_apply, U, Matrix.smul_apply, smul_eq_mul, map_mul, pow_succ',
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hp]
  rw [← he, h.sectionWeight_reduce hπ, hU]
  rfl

variable [IsLocalRing O]

theorem CellLaws.sectionWeight_invariant (h : CellLaws π c f)
    (hπ : π ≠ 0) (hnu : ¬ IsUnit π) (hc : 0 < c) (r : ℕ) :
    Invariant (residue π r π) c (sectionWeight π f r) := by
  intro g _ hd S
  obtain ⟨G,hG,hcG,eG⟩ := lift_principal hnu hc g hd
  obtain ⟨T,rfl⟩ : ∃ T : Sym n O, reduceSym π r T = S := ⟨_, reduceSym_symRep π r S⟩
  rw [← eG, ← reduceSym_congruence, h.sectionWeight_reduce hπ, h.sectionWeight_reduce hπ,
    fractionSym_congruence, h.2 G hG hcG]

end Cells

theorem IsSiegelSection.sectionWeight_reduce (h : IsSiegelSection π c χ f)
    (hπ : π ≠ 0) (r : ℕ) (S : Sym n O) :
    sectionWeight π f r (reduceSym π r S) = f (bigCell (fractionSym F π r S)) :=
  h.cellLaws.sectionWeight_reduce hπ r S

theorem IsSiegelSection.sectionWeight_lift (h : IsSiegelSection π c χ f)
    (hπ : π ≠ 0) (r : ℕ) (S : Sym n (Level π r)) :
    sectionWeight π f (r+1) (levelLift (timesPi π r) S) = sectionWeight π f r S :=
  h.cellLaws.sectionWeight_lift hπ r S

variable [IsLocalRing O]

theorem IsSiegelSection.sectionWeight_invariant (h : IsSiegelSection π c χ f)
    (hπ : π ≠ 0) (hnu : ¬ IsUnit π) (hc : 0 < c) (r : ℕ) :
    Invariant (residue π r π) c (sectionWeight π f r) :=
  h.cellLaws.sectionWeight_invariant hπ hnu hc r

/-- A vector of actual section values gives a family to which both
weighted stabilization and the finite criterion apply. -/
theorem section_compatible (hπ : π ≠ 0) (hnu : ¬ IsUnit π) (hc : 0 < c)
    (f : Fin (n+1) → Block n F → ℂ) (hf : ∀ i, IsSiegelSection π c χ (f i)) :
    Compatible π n c (fun r i => sectionWeight π (f i) r) :=
  ⟨fun k i => (hf i).sectionWeight_invariant hπ hnu hc (k+1),
   fun k i => (hf i).sectionWeight_lift hπ k⟩

end RamifiedSiegelSeries.Local

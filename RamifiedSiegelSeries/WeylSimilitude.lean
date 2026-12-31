module

public import RamifiedSiegelSeries.WeylEvaluation

/-!
# Conjugating by a symplectic similitude

The similitude diag(uI,I) scales the upper unipotent subgroup by u.
Its action on the i-th Weyl representative is a right translation by
an integral Levi element whose lower determinant is u^i.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

def similitude (u : Rˣ) (g : Block n R) : Block n R :=
  fromBlocks g.toBlocks₁₁ ((u:R) • g.toBlocks₁₂)
    ((↑u⁻¹:R) • g.toBlocks₂₁) g.toBlocks₂₂

theorem similitude_blocks (u : Rˣ) (a b c d : Matrix (Fin n) (Fin n) R) :
    similitude u (fromBlocks a b c d) =
      fromBlocks a ((u:R) • b) ((↑u⁻¹:R) • c) d := rfl

theorem similitude_inv (u : Rˣ) (g : Block n R) :
    similitude u⁻¹ (similitude u g) = g := by
  rw [← fromBlocks_toBlocks g, similitude_blocks, similitude_blocks]
  simp [smul_smul]

theorem similitude_mul (u : Rˣ) (g k : Block n R) :
    similitude u (g*k) = similitude u g * similitude u k := by
  rw [← fromBlocks_toBlocks g, ← fromBlocks_toBlocks k, fromBlocks_multiply,
    similitude_blocks, similitude_blocks, similitude_blocks, fromBlocks_multiply]
  simp [smul_add, smul_smul]

theorem similitude_mem (u : Rˣ) {g : Block n R}
    (hg : g ∈ symplecticGroup (Fin n) R) :
    similitude u g ∈ symplecticGroup (Fin n) R := by
  rw [← fromBlocks_toBlocks g] at hg ⊢
  rw [SymplecticGroup.fromBlocks_mem_iff] at hg
  rw [similitude_blocks, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Units.mul_inv, one_smul]
  exact ⟨congrArg _ hg.1, congrArg _ hg.2.1, hg.2.2⟩

theorem similitude_map {F : Type*} [Field F] [Algebra R F] (u : Rˣ) (g : Block n R) :
    similitude (Units.map (algebraMap R F).toMonoidHom u) (g.map (algebraMap R F)) =
      (similitude u g).map (algebraMap R F) := by
  rw [← fromBlocks_toBlocks g, fromBlocks_map, similitude_blocks, similitude_blocks,
    fromBlocks_map, fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> ext i j <;> simp

def partialUnit (u : Rˣ) (t : Fin (n+1)) : Matrix (Fin n) (Fin n) R :=
  diagonal (fun i => if i.val + t.val < n then 1 else (u:R))

theorem partialUnit_det (u : Rˣ) (t : Fin (n+1)) : (partialUnit u t).det = (u:R)^t.val := by
  classical
  let e : {i : Fin n // ¬ i.val + t.val < n} ≃ Fin t.val := {
    toFun := fun i => ⟨i.val.val + t.val - n, by have hi := i.property; omega⟩
    invFun := fun j => ⟨⟨n - t.val + j.val, by omega⟩, by simp; omega⟩
    left_inv := by
      intro i
      have hi := i.property
      apply Subtype.ext
      apply Fin.ext
      dsimp
      omega
    right_inv := by intro i; apply Fin.ext; dsimp; omega }
  rw [partialUnit, det_diagonal]
  have hc (i : Fin n) : (if i.val+t.val<n then 1 else (u:R)) =
      (if ¬ i.val+t.val<n then (u:R) else 1) := by rw [ite_not]
  simp_rw [hc]
  rw [← Finset.prod_filter, Finset.prod_const, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_fin]

theorem partialUnit_mem (u : Rˣ) (t : Fin (n+1)) :
    fromBlocks (partialUnit u⁻¹ t) 0 0 (partialUnit u t) ∈ symplecticGroup (Fin n) R := by
  have h : (partialUnit u⁻¹ t)ᵀ * (partialUnit u t) = 1 := by
    rw [partialUnit, partialUnit, diagonal_transpose, diagonal_mul_diagonal,
      ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    split <;> simp
  simp [SymplecticGroup.fromBlocks_mem_iff, h]

theorem similitude_weyl (u : Rˣ) (t : Fin (n+1)) :
    similitude u (weyl R t) =
      weyl R t * fromBlocks (partialUnit u⁻¹ t) 0 0 (partialUnit u t) := by
  let J := diagonal (fun i : Fin n => if i.val + t.val < n then (0:R) else 1)
  have h (v : Rˣ) : J * partialUnit v t = (v:R) • J := by
    unfold J partialUnit
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply]
    split_ifs <;> simp
  have e (v : Rˣ) : (1-J) * partialUnit v t = 1-J := by
    rw [Matrix.sub_mul, Matrix.one_mul, h]
    ext i j
    simp [J,partialUnit,diagonal_apply,Matrix.one_apply]
    split_ifs <;> simp
  change similitude u (fromBlocks (1-J) (-J) J (1-J)) =
    fromBlocks (1-J) (-J) J (1-J) * _
  simp only [similitude_blocks, fromBlocks_multiply, e, h, Matrix.mul_zero, zero_add,
    add_zero, Matrix.neg_mul, smul_neg]

end RamifiedSiegelSeries.Local

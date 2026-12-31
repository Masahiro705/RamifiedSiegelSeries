module

public import RamifiedSiegelSeries.DiagonalWeyl
public import RamifiedSiegelSeries.SectionDVR

/-!
# Evaluating a ramified section on a diagonal open cell

A nonintegral diagonal entry v is handled with the lower translation
v⁻¹, which belongs to the maximal ideal. The remaining zero entries
supply the long Weyl elements in the complementary coordinates.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n l : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

private def diagA (l : ℕ) (v : Fin n → F) :=
  diagonal (fun i : Fin n => if i.val < l then (v i)⁻¹ else 1)

private def diagB (F : Type*) [Field F] (n l : ℕ) :=
  diagonal (fun i : Fin n => if i.val < l then (-1 : F) else 0)

private def diagD (l : ℕ) (v : Fin n → F) :=
  diagonal (fun i : Fin n => if i.val < l then v i else 1)

private theorem diagonal_parabolic (v : Fin n → F) (hv : ∀ i : Fin n, i.val < l → v i ≠ 0) :
    fromBlocks (diagA l v) (diagB F n l) 0 (diagD l v) ∈ symplecticGroup (Fin n) F := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp only [diagA, diagB, diagD, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
    diagonal_transpose, diagonal_mul_diagonal, diagonal_eq_diagonal_iff, diagonal_eq_one,
    true_and]
  exact ⟨fun i => mul_comm _ _, funext fun i => by
    by_cases hi : i.val < l
    · simp [hi, hv i hi]
    · simp [hi]⟩

private theorem diagonal_factorization (hl : l ≤ n) (v : Fin n → F)
    (hv : ∀ i : Fin n, i.val < l → v i ≠ 0)
    (hz : ∀ i : Fin n, l ≤ i.val → v i = 0) (d : Fin n → F)
    (hd : ∀ i : Fin n, d i = if i.val < l then (v i)⁻¹ else 0) :
    bigCell ⟨diagonal v, isSymm_diagonal v⟩ =
      fromBlocks (diagA l v) (diagB F n l) 0 (diagD l v) *
        weyl F (⟨n-l, by omega⟩ : Fin (n+1)) * fromBlocks 1 0 (diagonal d) 1 := by
  have ht (i : Fin n) : i.val + (n-l) < n ↔ i.val < l := by omega
  simp only [bigCell, diagA, diagB, diagD, weyl, fromBlocks_multiply, fromBlocks_inj,
    ← diagonal_one, ← diagonal_zero, diagonal_mul_diagonal, diagonal_add, diagonal_neg,
    diagonal_sub, diagonal_eq_diagonal_iff, ht, hd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> by_cases hi : i.val < l <;> simp [hi]
  all_goals first | exact (mul_inv_cancel₀ (hv i hi)).symm | exact hz i (not_lt.mp hi)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem RamifiedSection.diagonal_cell (hf : RamifiedSection π 1 χ f)
    (hp : Irreducible π) (l : ℕ) (hl : l ≤ n) (v : Fin n → F)
    (hv : ∀ i : Fin n, i.val < l → v i ∉ Set.range (algebraMap O F))
    (hz : ∀ i : Fin n, l ≤ i.val → v i = 0) :
    f (bigCell ⟨diagonal v, isSymm_diagonal v⟩) =
      χ (∏ i : Fin n, if i.val < l then v i else 1) *
        f ((weyl O (⟨n-l, by omega⟩ : Fin (n+1))).map (algebraMap O F)) := by
  have hne (i : Fin n) (hi : i.val < l) : v i ≠ 0 := fun h0 =>
    hv i hi ⟨0, (map_zero _).trans h0.symm⟩
  have hd (i : Fin n) : ∃ a : O, π ∣ a ∧
      algebraMap O F a = if i.val < l then (v i)⁻¹ else 0 := by
    by_cases hi : i.val < l
    · rw [ite_eq_left hi]
      exact inv_in_maximal hp (hv i hi)
    · rw [ite_eq_right hi]
      exact ⟨0, dvd_zero _, map_zero _⟩
  choose a ha ea using hd
  let S : Sym n O := ⟨diagonal a, isSymm_diagonal a⟩
  have hS (i j : Fin n) : π^1 ∣ S.val i j := by
    rw [pow_one]
    change π ∣ diagonal a i j
    by_cases hij : i = j
    · subst j
      exact (diagonal_apply_eq a i).symm ▸ ha i
    · exact (diagonal_apply_ne a hij).symm ▸ dvd_zero _
  have hmap : (integralSym F S).val = diagonal (fun i => algebraMap O F (a i)) :=
    diagonal_map (map_zero _)
  rw [diagonal_factorization hl v hne hz _ ea, ← hmap, hf.mul_lower _ S hS,
    hf.2.1 _ _ _ (diagonal_parabolic v hne), weyl_map]
  rw [diagD, det_diagonal]

end RamifiedSiegelSeries.Local

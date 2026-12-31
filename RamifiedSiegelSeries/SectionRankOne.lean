module

public import RamifiedSiegelSeries.SectionRow

/-! # Explicit ramified sections in degree one

The two sections with values (1,0) and (0,1) at the identity and w are
defined on all matrices and satisfy both full covariance laws.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]
    {χ : F → ℂ}

def rankOneSection (O : Type*) [CommRing O] [Algebra O F] (χ : F → ℂ) (a b : ℂ)
    (X : Block 1 F) : ℂ :=
  rankOneRow O χ a b (X.toBlocks₂₁ 0 0) (X.toBlocks₂₂ 0 0)

theorem rankOneSection_id (O : Type*) [CommRing O] [Algebra O F] (h1 : χ 1 = 1) (a b : ℂ) :
    rankOneSection O χ a b 1 = a := by
  change rankOneRow O χ a b 0 1 = a
  simp [rankOneRow, h1]

theorem rankOneSection_w (O : Type*) [CommRing O] [Algebra O F] (h1 : χ 1 = 1) (a b : ℂ) :
    rankOneSection O χ a b (bigCell (symOne 0)) = b := by
  change rankOneRow O χ a b 1 0 = b
  rw [rankOneRow_integral a b _ _ (0 : O) (by simp), h1, one_mul]

theorem one_symplectic_iff {R : Type*} [CommRing R] (A B C D : Matrix (Fin 1) (Fin 1) R) :
    fromBlocks A B C D ∈ symplecticGroup (Fin 1) R ↔
      A 0 0 * D 0 0 - C 0 0 * B 0 0 = 1 := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  have ext (X Y : Matrix (Fin 1) (Fin 1) R) : X = Y ↔ X 0 0 = Y 0 0 := by
    refine ⟨fun h => congrArg (fun M => M 0 0) h, fun h => Matrix.ext fun i j => ?_⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
  simp only [ext, transpose_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.sub_apply,
    one_apply_eq, mul_comm, true_and]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

theorem rankOneSection_ramified (hp : Irreducible π)
    (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (hn : ∀ t : O, π ∣ t - 1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (a b : ℂ) : RamifiedSection π 1 χ (rankOneSection O χ a b) := by
  refine ⟨fun t ht => hn t (by simpa using ht), ?_, ?_⟩
  · intro A B D hp X
    rw [one_symplectic_iff, Matrix.zero_apply, zero_mul, sub_zero] at hp
    have hD : D 0 0 ≠ 0 := right_ne_zero_of_mul (hp ▸ one_ne_zero : A 0 0 * D 0 0 ≠ 0)
    rw [← fromBlocks_toBlocks X, fromBlocks_multiply]
    simp only [rankOneSection, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.zero_mul,
      zero_add, det_fin_one, Matrix.mul_apply, Fin.sum_univ_one]
    exact rankOneRow_left O hm _ _ _ _ _ hD
  · intro A B C D hp' hc X
    rw [one_symplectic_iff] at hp'
    rw [← fromBlocks_toBlocks X, fromBlocks_map, fromBlocks_multiply]
    simp only [rankOneSection, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
      det_fin_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply]
    exact rankOneRow_right hp hm hn hq a b _ _ _ _ _ _ hp' (by simpa using hc 0 0)

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.StandardSection

/-!
# Lower rows defining the long Weyl section

The support on the symplectic group consists precisely of bottom rows
(C,D) with C invertible and C⁻¹D integral. We start with transformations
of rows; symmetry will follow from the symplectic condition.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ}

def LongRow (O : Type*) [CommRing O] [Algebra O F] (g : Block n F) : Prop :=
  g ∈ symplecticGroup (Fin n) F ∧ IsUnit g.toBlocks₂₁ ∧
    ∃ M : Matrix (Fin n) (Fin n) O, g.toBlocks₂₂ = g.toBlocks₂₁ * M.map (algebraMap O F)

/-- The standard section at the long Weyl element, extended by zero
off the symplectic group. -/
def longSection (O : Type*) [CommRing O] [Algebra O F] (χ : F → ℂ) (g : Block n F) : ℂ :=
  if LongRow O g then χ g.toBlocks₂₁.det else 0

theorem long_block_inv {R : Type*} [CommRing R] {A B C D : Matrix (Fin n) (Fin n) R}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin n) R) :
    (fromBlocks A B C D)⁻¹ = fromBlocks Dᵀ (-Bᵀ) (-Cᵀ) Aᵀ := by
  rw [SymplecticGroup.inv_eq_symplectic_inv _ h]
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

theorem long_inv_mem {R : Type*} [CommRing R] {g : Block n R}
    (h : g ∈ symplecticGroup (Fin n) R) : g⁻¹ ∈ symplecticGroup (Fin n) R := by
  let u : symplecticGroup (Fin n) R := ⟨g,h⟩
  have e : (↑u⁻¹ : Block n R) = g⁻¹ := SymplecticGroup.coe_inv' u
  rw [← e]
  exact (u⁻¹).property

theorem long_parabolic_det {R : Type*} [CommRing R] {A B D : Matrix (Fin n) (Fin n) R}
    (h : fromBlocks A B 0 D ∈ symplecticGroup (Fin n) R) : IsUnit D := by
  have hmul := (SymplecticGroup.fromBlocks_mem_iff.mp h).2.2
  rw [transpose_zero, Matrix.zero_mul, sub_zero] at hmul
  rw [isUnit_iff_isUnit_det]
  have he := congrArg Matrix.det hmul
  rw [det_mul, det_transpose, det_one] at he
  exact isUnit_of_dvd_unit (dvd_mul_left _ A.det) (he.symm ▸ isUnit_one)

theorem LongRow.left {g : Block n F} (hg : LongRow O g)
    {A B D : Matrix (Fin n) (Fin n) F}
    (hp : fromBlocks A B 0 D ∈ symplecticGroup (Fin n) F) :
    LongRow O (fromBlocks A B 0 D * g) := by
  obtain ⟨hs, hu, M, hM⟩ := hg
  refine ⟨mul_mem hp hs, ?_, M, ?_⟩
  · rw [← fromBlocks_toBlocks g, fromBlocks_multiply, Matrix.zero_mul, zero_add,
      toBlocks_fromBlocks₂₁]
    exact (long_parabolic_det hp).mul hu
  · rw [← fromBlocks_toBlocks g, fromBlocks_multiply, Matrix.zero_mul, Matrix.zero_mul, zero_add,
      zero_add, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, hM, Matrix.mul_assoc]

theorem longSection_left (hm : UnitParameter O χ) (A B D : Matrix (Fin n) (Fin n) F)
    (hp : fromBlocks A B 0 D ∈ symplecticGroup (Fin n) F) (g : Block n F) :
    longSection O χ (fromBlocks A B 0 D * g) = χ D.det * longSection O χ g := by
  by_cases hg : LongRow O g
  · rw [longSection, ite_eq_left (hg.left hp), longSection, ite_eq_left hg, ← fromBlocks_toBlocks g,
      fromBlocks_multiply, Matrix.zero_mul, zero_add, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₁, det_mul, hm.1]
  · have hg' : ¬LongRow O (fromBlocks A B 0 D * g) := by
      intro hx
      have hi := long_inv_mem hp
      have he := long_block_inv hp
      rw [transpose_zero, neg_zero] at he
      rw [he] at hi
      have hy := hx.left hi
      rw [← Matrix.mul_assoc, ← he,
        nonsing_inv_mul _ (SymplecticGroup.symplectic_det hp), Matrix.one_mul] at hy
      exact hg hy
    rw [longSection, ite_eq_right hg', longSection, ite_eq_right hg, mul_zero]

end RamifiedSiegelSeries.Local

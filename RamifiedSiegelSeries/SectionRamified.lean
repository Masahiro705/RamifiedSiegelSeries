module

public import RamifiedSiegelSeries.SectionProduct
public import RamifiedSiegelSeries.SectionWeights
public import Mathlib.LinearAlgebra.SymplecticGroup

/-! # The parabolic and level laws for ramified sections

We use functions on matrices, so a function on the symplectic group may
be extended by zero. The right group consists of integral symplectic
matrices whose lower left block is divisible by π^c. The character is
written using the lower right block on both sides. For a ramified
quadratic character the inverse on units gives the same convention.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n c : ℕ} {O : Type*} [CommRing O] {π : O}
    {F : Type*} [Field F] [Algebra O F] {χ : F → ℂ} {f : Block n F → ℂ}

def symOne {R : Type*} [CommRing R] (x : R) : Sym 1 R :=
  ⟨Matrix.of (fun _ _ => x), IsSymm.ext fun _ _ => rfl⟩

@[simp] theorem symOne_apply {R : Type*} [CommRing R] (x : R) (i j : Fin 1) :
    (symOne x).val i j = x := rfl

/-- Full covariance, including the character conductor bound on principal units.
No support restriction on a particular double coset is necessary. -/
def RamifiedSection (π : O) (c : ℕ) (χ : F → ℂ) (f : Block n F → ℂ) : Prop :=
  (∀ a : O, π^c ∣ a - 1 → χ (algebraMap O F a) = 1) ∧
  (∀ A B D : Matrix (Fin n) (Fin n) F,
    fromBlocks A B 0 D ∈ symplecticGroup (Fin n) F → ∀ x,
    f (fromBlocks A B 0 D * x) = χ D.det * f x) ∧
  (∀ A B C D : Matrix (Fin n) (Fin n) O,
    fromBlocks A B C D ∈ symplecticGroup (Fin n) O → (∀ i j, π^c ∣ C i j) → ∀ x,
    f (x * (fromBlocks A B C D).map (algebraMap O F)) =
      χ (algebraMap O F D.det) * f x)

theorem levi_symplectic {R : Type*} [CommRing R] (g : Matrix (Fin n) (Fin n) R)
    (hg : IsUnit g) : fromBlocks g⁻¹ᵀ 0 0 g ∈ symplecticGroup (Fin n) R := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_transpose, transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
    sub_zero, nonsing_inv_mul _ ((isUnit_iff_isUnit_det g).mp hg), and_self]

theorem upper_symplectic {R : Type*} [CommRing R] (S : Sym n R) :
    fromBlocks 1 S.val 0 1 ∈ symplecticGroup (Fin n) R := by
  simp [SymplecticGroup.fromBlocks_mem_iff, S.property.eq]

theorem lower_symplectic {R : Type*} [CommRing R] (S : Sym n R) :
    fromBlocks 1 0 S.val 1 ∈ symplecticGroup (Fin n) R := by
  simp [SymplecticGroup.fromBlocks_mem_iff, S.property.eq]

theorem map_levi (F : Type*) [Field F] [Algebra O F] (g : Matrix (Fin n) (Fin n) O)
    (hg : IsUnit g) :
    (fromBlocks g⁻¹ᵀ 0 0 g).map (algebraMap O F) = levi (g.map (algebraMap O F)) := by
  have h : (g.map (algebraMap O F))⁻¹ = g⁻¹.map (algebraMap O F) := by
    apply inv_eq_right_inv
    rw [← Matrix.map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det g).mp hg)]
    exact map_one (algebraMap O F).mapMatrix
  simp [levi, fromBlocks_map, transpose_map, h]

namespace RamifiedSection

theorem char_one (h : RamifiedSection π c χ f) : χ 1 = 1 := by
  simpa using h.1 1 (by simp)

theorem toSiegel (h : RamifiedSection π c χ f) : IsSiegelSection π c χ f := by
  refine ⟨fun g hg => h.2.1 _ _ _ (levi_symplectic g hg), ?_, ?_, ?_, h.1⟩
  · intro X x
    rw [unipotent, h.2.1 _ _ _ (upper_symplectic X), det_one, h.char_one, one_mul]
  · intro x Y
    have he := h.2.2 _ _ _ _ (upper_symplectic Y) (by simp) x
    simpa [integralSym, unipotent, fromBlocks_map, h.char_one] using he
  · intro x g hg hd
    rw [← map_levi _ g hg, h.2.2 _ _ _ _ (levi_symplectic g hg) (by simp),
      h.1 _ (det_principal hd), one_mul]

theorem mul_lower (h : RamifiedSection π c χ f) (x : Block n F) (S : Sym n O)
    (hd : ∀ i j, π^c ∣ S.val i j) :
    f (x * fromBlocks 1 0 (integralSym F S).val 1) = f x := by
  have he := h.2.2 _ _ _ _ (lower_symplectic S) hd x
  simpa [integralSym, fromBlocks_map, h.char_one] using he

end RamifiedSection

end RamifiedSiegelSeries.Local

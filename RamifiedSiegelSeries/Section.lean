module

public import RamifiedSiegelSeries.SectionLift
public import RamifiedSiegelSeries.FiniteEquation

/-! # Open cell of a Siegel section

The character on the left is expressed using the determinant of the
**lower** diagonal block. This incorporates the modulus and the complex
parameter. Only a subgroup of the right level group is used here.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

abbrev Block (n : ℕ) (F : Type*) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F

variable {n : ℕ} {O : Type*} [CommRing O] {F : Type*} [Field F] [Algebra O F]

def unipotent (X : Sym n F) : Block n F := fromBlocks 1 X.val 0 1

def levi (g : Matrix (Fin n) (Fin n) F) : Block n F := fromBlocks (g⁻¹)ᵀ 0 0 g

def bigCell (X : Sym n F) : Block n F := fromBlocks 0 (-1) 1 X.val

def integralSym (F : Type*) [Field F] [Algebra O F] (Y : Sym n O) : Sym n F :=
  ⟨Y.val.map (algebraMap O F), Y.property.map _⟩

def sectionWeight (π : O) (f : Block n F → ℂ) (r : ℕ) (S : Sym n (Level π r)) : ℂ :=
  f (bigCell (fractionSym F π r (symRep π r S)))

/-- The four covariance relations used in descending to level weights.
These follow by restricting the usual parabolic and right level laws.
No cell formula, congruence invariance of a weight, or compatible system
of weights is part of the input. -/
def IsSiegelSection (π : O) (c : ℕ) (χ : F → ℂ) (f : Block n F → ℂ) : Prop :=
  (∀ g : Matrix (Fin n) (Fin n) F, IsUnit g → ∀ x, f (levi g * x) = χ g.det * f x) ∧
  (∀ X : Sym n F, ∀ x, f (unipotent X * x) = f x) ∧
  (∀ x, ∀ Y : Sym n O, f (x * unipotent (integralSym F Y)) = f x) ∧
  (∀ x, ∀ g : Matrix (Fin n) (Fin n) O, IsUnit g →
    (∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j) →
    f (x * levi (g.map (algebraMap O F))) = f x) ∧
  (∀ a : O, π^c ∣ a - 1 → χ (algebraMap O F a) = 1)

variable {π : O} {c : ℕ} {χ : F → ℂ} {f : Block n F → ℂ}

namespace IsSiegelSection

theorem levi_mul (h : IsSiegelSection π c χ f) (g : Matrix (Fin n) (Fin n) F)
    (hg : IsUnit g) (x : Block n F) : f (levi g * x) = χ g.det * f x := h.1 g hg x

theorem unipotent_mul (h : IsSiegelSection π c χ f) (X : Sym n F) (x : Block n F) :
    f (unipotent X * x) = f x := h.2.1 X x

theorem mul_unipotent (h : IsSiegelSection π c χ f) (x : Block n F) (Y : Sym n O) :
    f (x * unipotent (integralSym F Y)) = f x := h.2.2.1 x Y

theorem mul_levi (h : IsSiegelSection π c χ f) (x : Block n F)
    (g : Matrix (Fin n) (Fin n) O) (hg : IsUnit g)
    (hcongr : ∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j) :
    f (x * levi (g.map (algebraMap O F))) = f x := h.2.2.2.1 x g hg hcongr

theorem trivial (h : IsSiegelSection π c χ f) (a : O) (ha : π^c ∣ a - 1) :
    χ (algebraMap O F a) = 1 := h.2.2.2.2 a ha

end IsSiegelSection

theorem bigCell_mul_unipotent (X Y Z : Sym n F) (h : Z.val = X.val + Y.val) :
    bigCell X * unipotent Y = bigCell Z := by
  simp [bigCell, unipotent, fromBlocks_multiply, h, add_comm]

theorem bigCell_levi (g : Matrix (Fin n) (Fin n) F) (hg : IsUnit g) (X : Sym n F) :
    levi g * bigCell X * levi gᵀ = bigCell (congruence g X) := by
  have h₁ : g * g⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg)
  have h₂ : (g⁻¹)ᵀ * gᵀ = 1 := by rw [← transpose_mul, h₁, transpose_one]
  rw [transpose_nonsing_inv] at h₂
  simp [levi, bigCell, congruence, fromBlocks_multiply, h₁, h₂, transpose_nonsing_inv]

end RamifiedSiegelSeries.Local

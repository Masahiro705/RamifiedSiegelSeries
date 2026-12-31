module

public import RamifiedSiegelSeries.SectionRamified

/-!
# A Hecke operator at principal level one

Each upper-right entry has two new digits because the diagonal
element acts on the upper unipotent radical by the square of π.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
  {χ : F → ℂ} {f : Block n F → ℂ}

def heckeDiag (F : Type*) [Field F] [Algebra O F] (π : O) (n : ℕ) : Block n F :=
  fromBlocks (algebraMap O F π • 1) 0 0 ((algebraMap O F π)⁻¹ • 1)

def heckeDigit (π : O) (X : Sym n (Level π 2)) : Sym n O :=
  ⟨π • (symRep π 2 X).val, (symRep π 2 X).property.smul π⟩

def hecke (π : O) [Fintype (Level π 2)] [DecidableEq (Level π 2)]
    (f : Block n F → ℂ) (g : Block n F) : ℂ :=
  ∑ X : Sym n (Level π 2),
    f (g * unipotent (integralSym F (heckeDigit π X)) * heckeDiag F π n)

def K1Invariant (π : O) (f : Block n F → ℂ) : Prop :=
  ∀ k : Block n O, k ∈ symplecticGroup (Fin n) O → (residue π 1).mapMatrix k = 1 →
    ∀ g : Block n F, f (g * k.map (algebraMap O F)) = f g

theorem principal_blocks {A B C D : Matrix (Fin n) (Fin n) O} :
    (residue π 1).mapMatrix (fromBlocks A B C D) = 1 ↔
      (residue π 1).mapMatrix A = 1 ∧ (residue π 1).mapMatrix B = 0 ∧
      (residue π 1).mapMatrix C = 0 ∧ (residue π 1).mapMatrix D = 1 := by
  change (fromBlocks A B C D).map (residue π 1) = _ ↔ _
  rw [fromBlocks_map, ← fromBlocks_one (l := Fin n) (m := Fin n), fromBlocks_inj]
  rfl

theorem RamifiedSection.k1 (hf : RamifiedSection π 1 χ f) : K1Invariant π f := by
  intro k hk h1 g
  rw [← fromBlocks_toBlocks k] at hk h1 ⊢
  obtain ⟨_,_,hc,hd⟩ := principal_blocks.mp h1
  have hd' : π ^ 1 ∣ k.toBlocks₂₂.det - 1 := by
    rw [← residue_eq_iff, RingHom.map_det, hd, det_one, map_one]
  rw [hf.2.2 _ _ _ _ hk (fun i j => (residue_zero_iff π 1 _).mp
    (congrArg (fun M => M i j) hc)), hf.1 _ hd', one_mul]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.LevelQuotient

/-! # Symmetric coordinates on fractional lattices

Representatives are chosen using the same function for both entries of
each symmetric pair. No averaging of an arbitrary lift is needed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] {n : ℕ}

def reduceSym (π : O) (r : ℕ) (S : Sym n O) : Sym n (Level π r) :=
  levelLift (residue π r).toAddMonoidHom S

@[simp] theorem reduceSym_apply (π : O) (r : ℕ) (S : Sym n O) (i j : Fin n) :
    (reduceSym π r S).val i j = residue π r (S.val i j) := rfl

def symRep (π : O) (r : ℕ) (S : Sym n (Level π r)) : Sym n O :=
  let f := Function.surjInv (residue_surjective π r)
  ⟨S.val.map f, S.property.map f⟩

@[simp] theorem reduceSym_symRep (π : O) (r : ℕ) (S : Sym n (Level π r)) :
    reduceSym π r (symRep π r S) = S :=
  Subtype.ext <| Matrix.ext fun i j => Function.surjInv_eq (residue_surjective π r) (S.val i j)

variable (F : Type*) [Field F] [Algebra O F]

def fractionSym (π : O) (r : ℕ) (S : Sym n O) : Sym n F :=
  ⟨(algebraMap O F π ^ r)⁻¹ • S.val.map (algebraMap O F),
    (S.property.map (algebraMap O F)).smul _⟩

@[simp] theorem fractionSym_apply (π : O) (r : ℕ) (S : Sym n O) (i j : Fin n) :
    (fractionSym F π r S).val i j =
      (algebraMap O F π ^ r)⁻¹ * algebraMap O F (S.val i j) := rfl

end RamifiedSiegelSeries.Local

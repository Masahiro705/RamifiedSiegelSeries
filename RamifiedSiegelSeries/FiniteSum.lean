module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Finite Siegel sums

Coefficients of the quadratic polynomial are stored before symmetrizing.
The pairing counts each mixed coefficient once and works in characteristic two.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Matrix

abbrev Sym (n : ℕ) (R : Type*) := {S : Matrix (Fin n) (Fin n) R // S.IsSymm}

variable {R : Type*} [CommRing R] {n : ℕ}

def pair (C S : Matrix (Fin n) (Fin n) R) : R := ∑ i, ∑ j, C i j * S i j

def quad (C : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : R := v ⬝ᵥ (C *ᵥ v)

def Primitive (ψ : AddChar R ℂ) : Prop :=
  ∀ s : R, s ≠ 0 → ∃ a : R, ψ (a*s) ≠ 1

variable [Fintype R] [DecidableEq R]

def weightedSum (ψ : AddChar R ℂ) (C : Matrix (Fin n) (Fin n) R) (W : Sym n R → ℂ) : ℂ :=
  ∑ S : Sym n R, W S * ψ (-pair C S.val)

open scoped Classical in
def zeroFiber (π : R) (ψ : AddChar R ℂ) (C : Matrix (Fin n) (Fin n) R)
    (W : Sym n R → ℂ) : ℂ :=
  ∑ S : Sym n R, if ∀ i j, π ∣ S.val i j then W S * ψ (-pair C S.val) else 0

end RamifiedSiegelSeries.Local

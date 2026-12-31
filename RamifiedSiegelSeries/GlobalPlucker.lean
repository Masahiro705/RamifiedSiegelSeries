module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Integral Plücker coordinates of symplectic lower rows

The coordinates run over all ordered choices of n columns. Repeated
columns give zero minors. Taking the image removes repetitions of a
tuple while retaining the orientation of the lower frame.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix

abbrev Choice (n : ℕ) := Fin n → Fin n ⊕ Fin n
abbrev Vec (n : ℕ) := Choice n → ℤ

variable {n : ℕ}

def plucker (g : symplecticGroup (Fin n) ℤ) (j : Choice n) : ℤ :=
  (g.val.submatrix Sum.inr j).det

def oriented (n : ℕ) : Set (Vec n) := Set.range (plucker (n := n))

def height (H : Matrix (Choice n) (Choice n) ℝ) (v : Vec n) : ℝ :=
  (fun i => (v i : ℝ)) ⬝ᵥ H *ᵥ (fun i => (v i : ℝ))

end RamifiedSiegelSeries.Spherical

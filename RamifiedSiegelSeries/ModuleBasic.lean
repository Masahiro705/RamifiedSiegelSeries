module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.Submodule.Basic

/-! # The standard-section coordinates of the ramified Siegel module -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule
open Polynomial Finset

/-- At rank n we keep the coordinates 0 through n and pad the rest with zeros.
The same sequence in rank n+1 represents multiplication by the rank marker Y. -/
abbrev Row := ℕ → ℂ[X]

def Supported (n : ℕ) (v : Row) : Prop := ∀ t, n < t → v t = 0

def Low (n : ℕ) (v : Row) : Prop := ∀ t, X ^ (n-t) ∣ v t

def Vanish (q G : ℂ) (n : ℕ) (v : Row) : Prop :=
  ∀ (r a : ℕ), 0 < r → 2*r < n → a < r → ∀ x y : ℂ,
    q^(2*r) * x^2 = 1 → y^2 = G^2 * q^(2*a) →
    ∑ t : Fin (n+1), (v t.val).eval x * y^(n-t.val) = 0

def Sat (M : Submodule ℂ[X] Row) (v : Row) : Prop :=
  ∃ k : ℕ, (X : ℂ[X])^k • v ∈ M

def wall (q : ℂ) (m : ℕ) : ℂ[X] := 1 - C (q^m) * X^2

end RamifiedSiegelSeries.Local.SiegelModule

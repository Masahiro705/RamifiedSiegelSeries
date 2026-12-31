module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Doubly even self-dual binary codes of length 2k -/

@[expose] public section
namespace RamifiedSiegelSeries.Elliptic

abbrev Word (d : ℕ) := Fin d → ZMod 2

def wt {d : ℕ} (x : Word d) := ∑ i, (x i).val

structure TypeII (k : ℕ) where
  code : AddSubgroup (Word (2*k))
  even : ∀ x ∈ code, 4 ∣ wt x
  dual : ∀ y, y ∈ code ↔ ∀ x ∈ code, ∑ i, x i * y i = 0
  card : Nat.card code = 2^k

end RamifiedSiegelSeries.Elliptic

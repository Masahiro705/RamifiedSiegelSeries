module

public import RamifiedSiegelSeries.InsertionSlice
public import RamifiedSiegelSeries.InsertionCancellationProduct

/-! # Factored contribution of a chosen maximal index -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset

def count (a : ℕ → ℕ) (e j : ℕ) : ℕ :=
  ∑ l ∈ range j, if (e+1-a l)%2 = 1 then 1 else 0

def atom (p : Params) (a : ℕ → ℕ) (v : ℕ → ℂ) (e j : ℕ) : ℂ :=
  (if (e+1-a j)%2 = 1 then p.g * v j else 1) * (p.q * p.z⁻¹^(e+1-a j))

def factor (p : Params) (a : ℕ → ℕ) (v : ℕ → ℂ) (e t j : ℕ) : ℂ :=
  (p.pi * p.q) ^ (e+1) * (p.q ^ e)^t * V p (count a e j) (v j) *
    ∏ l ∈ range j, atom p a v e l

end RamifiedSiegelSeries.Insertion.Peak

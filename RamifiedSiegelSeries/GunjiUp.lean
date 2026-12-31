module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Gunji's quadratic U(p) matrix

Use the parameter X = p^s of Gunji, arXiv:2504.17245, §2. For
arXiv:2306.10696 the same variable is p^(2s). The scalar p^(n(k−s)/2)
in the former convention is removed. The character parameter χ represents
χₚ(−1). We work with the finite matrix of the local operator.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Finset Matrix

variable (p X χ : ℂ)

def τ (j : ℕ) : ℕ := j*(j+1)/2

/-- Quadratic entry of the triangular matrix on the cusp basis. -/
def entry (i j : ℕ) : ℂ :=
  if i ≤ j ∧ (j-i)%2 = 0 then
    X^i / p^τ j * χ^((j-i)/2) * p^(((j-i)/2)^2) *
      (∏ k ∈ Ioc i j, (p^k-1)) / (∏ k ∈ Ioc 0 ((j-i)/2), (p^(2*k)-1))
  else 0

def eigen (n : ℕ) (i : Fin (n+1)) : ℂ := X^i.val / p^τ i.val

def M (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => entry p X χ i.val j.val

@[simp] theorem M_apply {n : ℕ} (i j : Fin (n+1)) :
    M p X χ n i j = entry p X χ i.val j.val := rfl

@[simp] theorem entry_diag (i : ℕ) : entry p X χ i i = X^i / p^τ i := by
  simp [entry]

@[simp] theorem M_diag {n : ℕ} (i : Fin (n+1)) :
    M p X χ n i i = eigen p X n i := entry_diag p X χ _

/-- A second operator with simple spectrum on each parity block. -/
def d (i : ℕ) := X^2 / p^i + p^(i+1)
def f (i : ℕ) := -χ * (p^(i+1)-1) * (p^(i+2)-1) / p^(i+1)

def shift (i j : ℕ) : ℂ := if i+2 = j then f p χ i else 0

def D (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  diagonal (fun i => d p X i.val) + Matrix.of fun i j => shift p χ i.val j.val

theorem D_apply {n : ℕ} (i j : Fin (n+1)) :
    D p X χ n i j = (if i = j then d p X i.val else 0) + shift p χ i.val j.val := by
  simp [D,diagonal_apply]

end RamifiedSiegelSeries.Gunji

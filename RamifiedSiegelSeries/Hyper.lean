module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! # The terminating balanced kernel
The symmetric kernel is obtained by removing the reversible measure from the
columns of the even intertwining matrix. Its two spatial indices are half the
original indices. The parameter in the shifted factorials is `b = q⁻²`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

def poch (b z : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, (1 - z * b ^ k)
def grid (q : ℝ) (i : ℕ) : ℝ := (q ^ 2) ^ i
def base (q : ℝ) : ℝ := (q ^ 2)⁻¹
def Generic (q u : ℝ) : Prop := ∀ i j : ℕ, u * grid q i ≠ grid q j

/-- Part independent of the two indices in the terminating series. -/
def hypCoeff (q u : ℝ) (N k : ℕ) : ℝ :=
  base q ^ k * poch (base q) (u*q*grid q N) k * poch (base q) (u*q) k /
    (poch (base q) (grid q N) k * poch (base q) (base q) k)

/-- One term of the symmetric kernel, including the prefactor. -/
def hyp (q u : ℝ) (N i j k : ℕ) : ℝ :=
  base q ^ (i*j) *
    (poch (base q) (u*grid q j) i * poch (base q) (u*grid q i) j) /
    (poch (base q) (grid q N/q) i * poch (base q) (grid q N/q) j) *
    hypCoeff q u N k *
    (poch (base q) (grid q i) k * poch (base q) (grid q j) k) /
    (poch (base q) (u*grid q i) k * poch (base q) (u*grid q j) k)

/-- Symmetric kernel, before continuation across removable singularities. -/
def G (q u : ℝ) (N i j : ℕ) : ℝ :=
  ∑ k ∈ range (N+1), hyp q u N i j k

theorem hyp_symm (q u : ℝ) (N i j k : ℕ) : hyp q u N i j k = hyp q u N j i k := by
  unfold hyp
  rw [Nat.mul_comm i j]
  ring

theorem G_symm (q u : ℝ) (N i j : ℕ) : G q u N i j = G q u N j i := by
  exact sum_congr rfl fun k _ ↦ hyp_symm q u N i j k

@[simp] theorem poch_zero (b x : ℝ) : poch b x 0 = 1 := by simp [poch]

theorem poch_succ (b x : ℝ) (k : ℕ) :
    poch b x (k+1) = poch b x k * (1 - x * b ^ k) := prod_range_succ _ k

theorem G_zero_col (q u : ℝ) (N i : ℕ) :
    G q u N i 0 = poch (base q) u i / poch (base q) (grid q N / q) i := by
  unfold G
  rw [sum_eq_single 0]
  · simp [hyp, hypCoeff, grid]
  · intro k _ hk
    have hz : poch (base q) (grid q 0) k = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp [grid])
    simp [hyp, hz]
  · simp

end RamifiedSiegelSeries

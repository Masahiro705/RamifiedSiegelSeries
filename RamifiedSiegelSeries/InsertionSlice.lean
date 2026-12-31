module

public import RamifiedSiegelSeries.InsertionTie

/-! # Configurations whose active indices are confined to an initial segment -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset
open scoped Classical

variable {m t e j : ℕ} {c : Config m} {i : Fin (m+1)}

def slice (A : Fin m → ℕ) (t e j : ℕ) : Finset (Config m) :=
  (domain A t).filter fun c ↦ ∀ l, c.x t l = 0 ∨ (c.x t l = e+1 ∧ l.val < j)

@[simp] theorem mem_slice {A : Fin m → ℕ} :
    c ∈ slice A t e j ↔ Admissible A t c ∧
      ∀ l, c.x t l = 0 ∨ (c.x t l = e+1 ∧ l.val < j) := by
  simp [slice]

/-- Insert a fixed point carrying the largest permitted label t+e. -/
def put (i : Fin (m+1)) (c : Config m) (t e : ℕ) : Config (m+1) :=
  ⟨i.insertNth i (fun j ↦ i.succAbove (c.s j)), i.insertNth (t+e) c.b⟩

@[simp] theorem put_s : (put i c t e).s i = i := by simp [put]
@[simp] theorem put_b : (put i c t e).b i = t+e := by simp [put]
@[simp] theorem put_s' (j : Fin m) :
    (put i c t e).s (i.succAbove j) = i.succAbove (c.s j) := by simp [put]
@[simp] theorem put_b' (j : Fin m) :
    (put i c t e).b (i.succAbove j) = c.b j := by simp [put]
@[simp] theorem put_x : (put i c t e).x t i = e+1 := by simp [Config.x]; omega
@[simp] theorem put_x' (j : Fin m) :
    (put i c t e).x t (i.succAbove j) = c.x t j := by simp [Config.x]

end RamifiedSiegelSeries.Insertion.Peak

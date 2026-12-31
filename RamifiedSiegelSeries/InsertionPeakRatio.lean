module

public import RamifiedSiegelSeries.InsertionPeak
import Mathlib.Tactic.FieldSimp

/-! # Adjacent factors in a run of maximal exponents -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset

variable {p : Params} {q : ℝ} {a : ℕ → ℕ} {v : ℕ → ℂ} {b e d t k : ℕ}

private theorem count_step (ha : ∀ l < d, a (b+l) = e) (i : ℕ) (hi : i ≤ d) :
    count a e (b+i) = count a e b + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    unfold count at *
    rw [← Nat.add_assoc, sum_range_succ, ha i hi, ih (by omega)]
    simp [add_assoc]

private theorem factor_step (hz : p.z ≠ 0) (ha : ∀ l < d, a (b+l) = e)
    (i : ℕ) (hi : i+1 < d) :
    factor p a v e t (b+(i+1)) = factor p a v e t (b+i) *
      (if (count a e b+i)%2 = 0 then -1 else -p.q * p.g^2 * v (b+i) * v (b+(i+1))) := by
  unfold factor
  rw [count_step ha _ hi.le, count_step ha i (by omega), ← Nat.add_assoc b, prod_range_succ]
  have hh : atom p a v e (b+i) = p.g * v (b+i) * (p.q * p.z⁻¹) := by
    simp [atom, ha i (by omega)]
  rw [hh]
  generalize (∏ l ∈ range (b + i), atom p a v e l) = X
  generalize (p.pi * p.q) ^ (e + 1) * (p.q ^ e) ^ t = Y
  generalize count a e b = w
  by_cases he : (w+i)%2 = 0
  · simp only [V, show (w+(i+1))%2 = 1 by omega, he, Nat.zero_ne_one, ite_true, ite_false,
      L, Params.q]
    field_simp
  · simp only [V, show ¬ (w+(i+1))%2 = 1 by omega, show (w+i)%2 = 1 by omega,
      Nat.one_ne_zero, ite_true, ite_false, L, Params.q]
    field_simp

/-- The factors in the actual weight satisfy the adjacent-ratio criterion,
with the signs of the negated unit parts and ε equal to the squared Gauss sum. -/
theorem factor_run_iff (hq : 1 < q) (hp : p.q = (q:ℂ)) (hpi : p.pi ≠ 0)
    (hg : p.g^4 = 1) (hu : ∀ l < b+d, v l ^ 2 = 1)
    (ha : ∀ l < d, a (b+l) = e) (hd : 0 < d) (hk : k ≤ d) :
    (Cancellation.run (fun l ↦ factor p a v e t (b+l)) d).coeff k = 0 ↔
      Cancellation.criterion (fun l ↦ v (b+l)) (count a e b) d k := by
  have hpq : p.q ≠ 0 := by
    rw [hp]
    exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hz : p.z ≠ 0 := by
    intro h
    exact hpq (by simp [Params.q, h])
  have hg0 : p.g ≠ 0 := by
    intro h
    simp [h] at hg
  have hv (l : ℕ) (hl : l < b+d) : v l ≠ 0 := by
    intro h
    simpa [h] using hu l hl
  refine Cancellation.run_iff (ε := p.g^2) hq ⟨?_, ?_, ?_⟩ ?_ hd hk
  · rw [← pow_mul]
    exact hg
  · exact fun i hi ↦ hu _ (by omega)
  · intro i hi
    rw [← hp]
    exact factor_step hz ha i hi
  · simp only [factor, Nat.add_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (mul_ne_zero hpi hpq)) (pow_ne_zero _ (pow_ne_zero _ hpq))) ?_)
        (prod_ne_zero_iff.mpr fun l hl ↦ ?_)
    · unfold V
      split
      · exact neg_ne_zero.mpr (inv_ne_zero hpq)
      · exact mul_ne_zero (mul_ne_zero (inv_ne_zero hz) hg0) (hv b (by omega))
    · replace hl := mem_range.mp hl
      refine mul_ne_zero ?_ (mul_ne_zero hpq (pow_ne_zero _ (inv_ne_zero hz)))
      split
      · exact mul_ne_zero hg0 (hv l (by omega))
      · exact one_ne_zero

end RamifiedSiegelSeries.Insertion.Peak

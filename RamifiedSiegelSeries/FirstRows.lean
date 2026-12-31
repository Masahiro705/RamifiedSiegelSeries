module

public import RamifiedSiegelSeries.OddRow
public import RamifiedSiegelSeries.Complex

/-!
# Evaluation from the parity support of the first row

For even degree the relevant restriction of the eigenvector consists of
its even coordinates. For odd degree it consists of its odd coordinates.
The parameter is arbitrary: no nonvanishing assumptions on the spectral
products enter either identity.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

/-- Specialization of the first row never involves a parameter-dependent denominator. -/
theorem specialize_first {q : ℝ} (hq : 1 < q) (u : ℂ) (N i : ℕ) :
    specialize u (kernelPoly q N 0 i) =
      cPoch (base q) u i / cPoch (base q) (grid q N / q : ℝ) i := by
  rw [specialize, cKernelPoly_eval_entry q u N 0 i hq
    (fun _ _ _ h => by omega) (by omega)]
  simp [cG, grid, cPoch, Normalization.poch]

/-- The first row in even degree, without the common scalar. -/
theorem even_first_row {q : ℝ} (hq : 1 < q) (u : ℂ) {N j : ℕ} (hj : j ≤ 2*N) :
    (∑ i : Fin (N+1), (weight q N i : ℂ) *
      (cPoch (base q) u i / cPoch (base q) (grid q N / q : ℝ) i) *
      (P q (2*N) (2*i.val) j : ℂ)) =
    cSpectral q u N (min j (2*N-j)) * (P q (2*N) 0 j : ℂ) := by
  have h := congrArg (specialize u) (diagonal_polynomial hq 0 hj)
  simpa only [rowValue, entry, map_sum, map_mul, specialize_C, specialize_spectral,
    Fin.val_zero, specialize_first hq, evenCol, cut, Nat.mul_zero] using h

/-- Full first-row sum in degree `2N`. -/
theorem first_row_even {q : ℝ} (hq : 1 < q) (u : ℂ) {N j : ℕ} (hj : j ≤ 2*N)
    (a : Fin (2*N+1) → ℂ)
    (hz : ∀ k : Fin (2*N+1), k.val % 2 = 1 → a k = 0)
    (ha : ∀ i : Fin (N+1), a ⟨2*i.val, by omega⟩ =
      cEvenScalar q u N * (weight q N i : ℂ) *
        (cPoch (base q) u i / cPoch (base q) (grid q N / q : ℝ) i)) :
    (∑ k, a k * cFullCol q 1 (2*N) j k) =
      (cEvenScalar q u N * cSpectral q u N (min j (2*N-j))) * cFullCol q 1 (2*N) j 0 := by
  simp only [cFullCol, one_pow, one_mul, fullCol, cut, Fin.val_zero]
  symm
  rw [mul_assoc, ← even_first_row hq u hj, mul_sum]
  refine Fintype.sum_of_injective
    (fun i : Fin (N+1) => (⟨2*i.val, by omega⟩ : Fin (2*N+1))) ?_ _ _ ?_ ?_
  · intro i k he
    have : 2*i.val = 2*k.val := congrArg Fin.val he
    omega
  · intro k hk
    have he : k.val % 2 = 1 := by
      by_contra h
      exact hk ⟨⟨k.val/2, by omega⟩, Fin.ext (show 2*(k.val/2) = k.val by omega)⟩
    rw [hz k he, zero_mul]
  · intro i
    rw [ha]
    simp only [mul_assoc]

/-- Full first-row sum in degree `2N+1`. -/
theorem first_row_odd {q : ℝ} (hq : 1 < q) (u : ℂ) {N j : ℕ} (hj : j ≤ 2*N+1)
    (a : Fin (2*N+1+1) → ℂ)
    (hz : ∀ k : Fin (2*N+1+1), k.val % 2 = 0 → a k = 0)
    (ha : ∀ i : Fin (N+1), a ⟨2*i.val+1, by omega⟩ =
      oddScalar q u N * (oddWeight q N i : ℂ) *
        (cPoch (base q) (u/q) i / cPoch (base q) (grid q N / q : ℝ) i)) :
    (∑ k, a k * cFullCol q 1 (2*N+1) j k) =
      (oddScalar q u N * oddSigned q u N j) * cFullCol q 1 (2*N+1) j 0 := by
  simp only [cFullCol, one_pow, one_mul, fullCol, cut, Fin.val_zero]
  symm
  rw [mul_assoc, ← odd_first_row hq u hj, mul_sum]
  refine Fintype.sum_of_injective
    (fun i : Fin (N+1) => (⟨2*i.val+1, by omega⟩ : Fin (2*N+1+1))) ?_ _ _ ?_ ?_
  · intro i k he
    have : 2*i.val+1 = 2*k.val+1 := congrArg Fin.val he
    omega
  · intro k hk
    have he : k.val % 2 = 0 := by
      by_contra h
      exact hk ⟨⟨k.val/2, by omega⟩, Fin.ext (show 2*(k.val/2)+1 = k.val by omega)⟩
    rw [hz k he, zero_mul]
  · intro i
    rw [ha]
    simp only [mul_assoc]

end RamifiedSiegelSeries

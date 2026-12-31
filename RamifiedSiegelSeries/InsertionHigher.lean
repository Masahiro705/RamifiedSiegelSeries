module

public import RamifiedSiegelSeries.InsertionPeak

/-! # Removing the strictly larger exponents from a peak block -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset
open scoped ComplexOrder

private theorem nonzero_factor {p : Params} {m : ℕ} {u : Fin m → ℂ}
    (hp : Regular p) (hu : ∀ i, u i ≠ 0) {v : ℂ} (hv : v ≠ 0)
    (A : Fin m → ℕ) (h : ℕ) :
    P {p with T := 1} A u h * V p (r A h) v ≠ 0 := by
  apply mul_ne_zero
  · simp only [P, mul_one]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.pi_ne) (pow_ne_zero _ hp.z_ne))
      (prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    split
    · exact mul_ne_zero hp.g_ne (hu i)
    · exact one_ne_zero
  · unfold V
    split
    · exact neg_ne_zero.mpr (inv_ne_zero (zero_lt_one.trans hp.q_gt).ne')
    · exact mul_ne_zero (mul_ne_zero (inv_ne_zero hp.z_ne) hp.g_ne) hv

/-- Successively removing all entries after the block [b,b+d) preserves
vanishing of the coefficient at the upper bound. -/
theorem strip {m b t e d : ℕ} {p : Params} (A : ℕ → ℕ) (u : ℕ → ℂ)
    (hp : Regular p) (ha : ∀ i j, i ≤ j → j < m → A i ≤ A j)
    (hu : ∀ i < m, u i ≠ 0) (h : t < b+d) (hl : b+d ≤ m) (he : A t = e)
    (hs : ∀ i, b+d ≤ i → i < m → e < A i) :
    ((poly p (fun i : Fin m ↦ u i.val) (fun i ↦ A i.val) t).coeff
        (top (fun i : Fin m ↦ A i.val) t) = 0 ↔
      (poly p (fun i : Fin (b+d) ↦ u i.val) (fun i ↦ A i.val) t).coeff
        (top (fun i : Fin (b+d) ↦ A i.val) t) = 0) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hd : b+d = m+1
    · rw [hd]
    have hb : b+d ≤ m := by omega
    let B : Fin m → ℕ := fun i ↦ A i.val
    let w : Fin m → ℂ := fun i ↦ u i.val
    have hB : extend B (A m) = fun i : Fin (m+1) ↦ A i.val := by
      funext i
      cases i using Fin.lastCases <;> simp [B]
    have hw : extend w (u m) = fun i : Fin (m+1) ↦ u i.val := by
      funext i
      cases i using Fin.lastCases <;> simp [w]
    have ht : Cut (extend B (A m)) t (e+1) := by
      rw [hB, ← he]
      exact fun i ↦ ⟨fun h' ↦ Nat.succ_le_succ (ha _ _ h'.le (by omega)),
        fun h' ↦ Nat.succ_le_succ (ha _ _ h' i.isLt)⟩
    have hmax : ∀ i, B i ≤ A m := fun i ↦ ha _ _ i.isLt.le (Nat.lt_succ_self _)
    have hn : ∀ i, w i ≠ 0 := fun i ↦ hu _ (by omega)
    have hp' := nonzero_factor hp hn (hu m (by omega)) B (A m + 1)
    rw [← hB, ← hw, coeff_extend p w (u m) hp.z_ne (by omega) hmax ht (hs m hb (by omega)),
      mul_eq_zero, or_iff_right hp']
    exact ih (fun i j hij hj ↦ ha i j hij (by omega)) (fun i hi ↦ hu i (by omega)) hb
      (fun i h₁ h₂ ↦ hs i h₁ (by omega))

end RamifiedSiegelSeries.Insertion.Peak

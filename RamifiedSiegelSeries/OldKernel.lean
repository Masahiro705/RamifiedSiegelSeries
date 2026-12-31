module

public import RamifiedSiegelSeries.Coeff
public import RamifiedSiegelSeries.OldIdentity
public import RamifiedSiegelSeries.OldI
public import RamifiedSiegelSeries.OldLeft

/-! # Asymmetric kernel: telescoping up to the last row
To identify the kernel by propagation from row zero, one only needs the
intertwining equation for rows `i < N`. This range also ensures the term at
`k = N` vanishes. The certificate mixes the upward shift in the first
coordinate and the downward shift in the second.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

namespace Old

variable {q u : ℝ} {N i j k : ℕ}

def cert (q u : ℝ) (N i j k : ℕ) : ℝ :=
  let a := grid q N
  let x := grid q i
  let y := grid q j
  C q a (base q^k) * (x/q*oldHyp q u N i j k -
    q*x^2/(q^2*x-1)*oldHyp q u N (i+1) j k - y/(y-a*q^2)*prev q u N i j k)

lemma end_zero (hq : 1 < q) (u : ℝ) (N i j : ℕ) : cert q u N i j (N+1) = 0 := by
  have ha : grid q N*q^2*base q^(N+1) = 1 := by
    rw [mul_comm (grid q N), ← Kernel.grid_succ, Kernel.base_pow,
      mul_inv_cancel₀ (Kernel.grid_pos hq _).ne']
  simp [cert, C, ha]

private lemma gap_top (hq : 1 < q) (hj : j ≤ N) : grid q j - grid q N*q^2 ≠ 0 := by
  rw [mul_comm (grid q N), ← Kernel.grid_succ]
  exact sub_ne_zero.mpr (Kernel.grid_lt hq (Nat.lt_succ_of_le hj)).ne

private lemma gap_next (hq : 1 < q) (N i j k : ℕ) :
    grid q j - grid q N*q*grid q i*base q^k ≠ 0 := by
  have hd := old_gap hq N (i+1) j k
  rw [Kernel.grid_succ] at hd
  intro he
  exact hd (by linear_combination -q*he)

private lemma cert_next (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (hi : i < N) (hj : j ≤ N) (hk : k ≤ N) :
    cert q u N i j (k+1) =
      T q u (grid q N) (grid q i) (grid q j) (base q^k) * oldHyp q u N i j k := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [end_zero hq]
    have hz : poch (base q) (grid q i) k = 0 := by
      refine prod_eq_zero (mem_range.mpr hi) ?_
      simp [Kernel.base_pow, (Kernel.grid_pos hq i).ne']
    simp [oldHyp, hz]
  · have hs := step hq hu hu0 (i+1) j hk
    dsimp only at hs
    rw [Kernel.grid_succ] at hs
    exact shifted_relation (zero_lt_one.trans hq).ne' (Kernel.grid_succ_ne hq i)
      (gap_top hq hj) (gap_next hq N i j k)
      (up hq hu hu0 hi hj hk.le) (prev_left hq hu hu0 hi hj hk.le)
      (step hq hu hu0 i j hk) hs (prev_step hq hu hu0 hi hj hk)

lemma telescope (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (hi : i < N) (hj : j ≤ N) (hk : k ≤ N) :
    lower q i * oldHyp q u N (i-1) j k + middle q N i * oldHyp q u N i j k +
      upper q N i * oldHyp q u N (i+1) j k -
      (lower q j * oldHyp q u N i (j-1) k + middle q N j * oldHyp q u N i j k +
        upper q N j * oldHyp q u N i (j+1) k) =
      cert q u N i j (k+1) - cert q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hz : base q ^ k ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hq0))
  have hr := right hq hu hu0 hi hj hk
  have hd := down hq hu hu0 hi hj hk
  have hl := prev_lower hq hu hu0 hi hj hk
  dsimp only at hr hd hl
  rw [eq_sub_iff_add_eq, cert_next hq hu hu0 hi hj hk]
  simp only [lower, upper, middle, show ∀ n : ℕ, q^(2*n) = grid q n from fun n ↦ pow_mul q 2 n]
  rw [show grid q N - grid q j * q = grid q N - q * grid q j by ring, hr, hd, hl]
  exact local_relation hq0 hu0 (Kernel.grid_pos hq N).ne' hz
    (Kernel.grid_succ_ne hq i) (gap_top hq hj) (Kernel.gap hu i j) (old_gap hq N i j k)
    (up hq hu hu0 hi hj hk) (prev_left hq hu hu0 hi hj hk)

end Old

theorem oldG_comm {q u : ℝ} {N i j : ℕ}
    (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (hi : i < N) (hj : j ≤ N) :
    lower q i * oldG q u N (i-1) j + middle q N i * oldG q u N i j +
      upper q N i * oldG q u N (i+1) j =
    lower q j * oldG q u N i (j-1) + middle q N j * oldG q u N i j +
      upper q N j * oldG q u N i (j+1) := by
  have ht := sum_congr (rfl : range (N+1) = range (N+1))
    (fun k h ↦ Old.telescope hq hu hu0 hi hj (Nat.le_of_lt_succ (mem_range.mp h)))
  rw [sum_range_sub, Old.end_zero hq, show Old.cert q u N i j 0 = 0 by
    simp [Old.cert, Old.C], sub_zero] at ht
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at ht
  exact sub_eq_zero.mp ht

end RamifiedSiegelSeries

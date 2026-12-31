module

public import RamifiedSiegelSeries.Transformation
public import RamifiedSiegelSeries.OldContinuation

/-! # Original asymmetric expression and its diagonalization -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Polynomial Matrix

/-- A polynomial transformation identity, with the asymmetric denominator cleared. -/
theorem oldNumerator_eq {q : ℝ} (hq : 1 < q) {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    oldNumerator q N i j = oldDenominator q i * kernelPoly q N i j := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  apply eq_of_generic hq
  intro u hu
  by_cases hu0 : u = 0
  · simp [hu0]
  rw [eval_mul, eval_mul, eval_mul, kernelPoly_eval hq hu, oldNumerator_eval hq hu hu0,
    oldG_eq_G hq hu hu0 hi hj]

theorem cOldG_eq {q : ℝ} (hq : 1 < q) {u : ℂ} (hu : u ≠ 0)
    {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hd : cPoch (base q) ((base q : ℂ)/u) i ≠ 0) :
    cOldG q u N i j = specialize u (kernelPoly q N i j) := by
  rw [cOldG_eval hq hu _ _ _ hd, oldNumerator_eq hq hi hj, map_mul,
    mul_div_cancel_left₀ _ (cOldDenominator_ne hu i hd)]

theorem cOldG_termination {q : ℝ} (hq : 1 < q) (u : ℂ) {N i j : ℕ} (hj : j ≤ N) :
    cOldG q u N i j = ∑ k ∈ range (min i (N-j) + 1), cOldHyp q u N i j k := by
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ (by omega))) ?_
  intro k _ hk
  rw [mem_range] at hk
  have hz (d : ℕ) (hd : d < k) : cPoch (base q) (grid q d) k = 0 := by
    rw [← ofReal_poch]
    have h : poch (base q) (grid q d) k = 0 := prod_eq_zero (mem_range.mpr hd)
      (by simp [Kernel.base_pow, (Kernel.grid_pos hq d).ne'])
    rw [h, Complex.ofReal_zero]
  by_cases e : i < k
  · simp [cOldHyp, hz _ e]
  have he : (grid q N : ℂ) / grid q j = grid q (N-j) := by
    rw [← Complex.ofReal_div, grid, grid, grid, pow_sub₀ _ (pow_ne_zero 2
      (zero_lt_one.trans hq).ne') hj, div_eq_mul_inv]
  simp [cOldHyp, he, hz (N-j) (by omega)]

/-- Original even matrix. The factor 'weight' includes both (q^(2N); b)_j
and (q^(2N-1); b)_j, and the power b^j. The sum is the asymmetric formula. -/
def originalEntry (q : ℝ) (u β : ℂ) (N i j : ℕ) : ℂ :=
  β^(2*N+2*i-2*j) * cOldScalar q u N * weight q N j *
    ∑ k ∈ range (min i (N-j)+1), cOldHyp q u N i j k

theorem originalEntry_eq {q : ℝ} (hq : 1 < q) {u β : ℂ} (hu : u ≠ 0) (hβ : β ≠ 0)
    {N : ℕ} (i j : Fin (N+1)) (hd : cPoch (base q) ((base q:ℂ)/u) i.val ≠ 0) :
    originalEntry q u β N i j = M q u β N i j := by
  have hβpow : β^(2*N+2*i.val-2*j.val) = β^(2*N)*β^(2*i.val)/β^(2*j.val) := by
    rw [eq_div_iff (pow_ne_zero _ hβ), ← pow_add, Nat.sub_add_cancel (by omega), pow_add]
  rw [originalEntry, ← cOldG_termination hq _ (Nat.le_of_lt_succ j.isLt),
    cOldG_eq hq hu (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hd,
    cOldScalar_eq (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne') hu, hβpow]
  simp only [M, Matrix.smul_apply, smul_eq_mul, block, of_apply, entry, map_mul, specialize_C]
  ring

/-- Original ₄φ₃ formula acting on the q-Krawtchouk columns,
with only the row-specific and column-specific parameter exclusions. -/
theorem original_eigen {q : ℝ} (hq : 1 < q) {u β : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    {N m : ℕ} (hm : m ≤ 2*N) (i : Fin (N+1))
    (hd : cPoch (base q) ((base q:ℂ)/u) i.val ≠ 0)
    (hden : cPoch ((q:ℂ)^2) (q/((q:ℂ)^(2*N)*u)) m ≠ 0) :
    ∑ j : Fin (N+1), originalEntry q u β N i j * cEvenCol q β N m j =
      β^(2*N) * cLambdaZero q u N * cLambdaRatio q u N m * cEvenCol q β N m i := by
  simp only [originalEntry_eq hq hu hβ i _ hd]
  exact congrFun (M_eigen hq hβ hu hm hden) i

end RamifiedSiegelSeries

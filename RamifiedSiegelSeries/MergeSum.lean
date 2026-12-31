module

public import RamifiedSiegelSeries.MergeWeight
public import RamifiedSiegelSeries.InsertionPeakRatio
import Mathlib.Algebra.BigOperators.Intervals

/-! # The sum with a prescribed number of indices at maximal depth

The recurrence deletes the last selected index. It leaves every earlier
coordinate unchanged and decreases both the dimension and the number
of selected indices by one. Their difference is the dimension of the
capped sum. Rescaling the polynomial variable then gives (9.2).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset Polynomial Cancellation

variable {m r t e b j k : ℕ} {a : ℕ → ℕ} {v : ℕ → ℂ} (p : Params)

private theorem run_zero (u : ℕ → ℂ) (j : ℕ) : (run u j).coeff 0 = 1 := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [show run u (j+1) = run u j * lin (u j) from prod_range_succ _ _, lin_zero, ih]

/-- Restoring the original dimension in each factor multiplies the
coefficient by the square of the pair correction. -/
private theorem factor_rescale (a : ℕ → ℕ) (v : ℕ → ℂ) (e b j : ℕ) (hk : k ≤ m) :
    (run (fun l ↦ factor p a v e (m-1) (b+l)) j).coeff k =
      (run (fun l ↦ factor p a v e (m-k) (b+l)) j).coeff k * correction p e k ^ 2 := by
  by_cases h : k = 0
  · simp [h, run_zero, correction]
  let z := (p.q^e)^(k-1)
  have he : m-1 = (m-k) + (k-1) := by omega
  have hc : z^k = correction p e k ^ 2 := by
    rw [correction, ← pow_mul (p.q^e) _ 2, sum_range_id_mul_two, mul_comm k, pow_mul]
  have hr : run (fun l ↦ factor p a v e (m-1) (b+l)) j =
      (run (fun l ↦ factor p a v e (m-k) (b+l)) j).comp (C z * X) := by
    rw [run, run, Polynomial.prod_comp]
    apply prod_congr rfl
    intro i _
    rw [lin, lin, add_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
    have hf : factor p a v e (m-1) (b+i) = factor p a v e (m-k) (b+i) * z := by
      rw [factor, he, pow_add (p.q^e), factor]
      dsimp only [z]
      ring
    rw [hf]
  rw [hr, coeff_rescale, hc]

private theorem merge_formula_zero (A : Fin m → ℕ) (u : Fin m → ℂ)
    (he : ∀ i, b ≤ i.val → A i = e)
    (he' : ∀ i, b ≤ i → i < m → a i = e)
    (h : ∀ i, i.val < b+j → A i = a i.val ∧ u i = v i.val) :
    (∑ c ∈ merge A t e (b+j) 0, weight p A u c t) =
    capped p a v m t e * (p.T^(e+1))^0 * correction p e 0 *
      (run (fun l ↦ factor p a v e m (b+l)) j).coeff 0 := by
  rw [base_merge p he he' (fun i hi ↦ h i (by omega)), run_zero]
  simp [correction]

/-- A partial sum in which only the first j indices of the tied block
can occur at maximal depth, with r surviving coordinates. -/
theorem merge_formula (A : Fin m → ℕ) (u : Fin m → ℂ)
    (hr : m = r+k) (hj : b+j ≤ m)
    (ha : Monotone A) (hA : ∀ i, A i ≤ e)
    (hb : ∀ i, i.val < b → A i < e)
    (he : ∀ i, b ≤ i.val → A i = e)
    (he' : ∀ i, b ≤ i → i < r → a i = e)
    (h : ∀ i, i.val < b+j → A i = a i.val ∧ u i = v i.val) :
    (∑ c ∈ merge A t e (b+j) k, weight p A u c t) =
    capped p a v r t e * (p.T^(e+1))^k * correction p e k *
      (run (fun l ↦ factor p a v e r (b+l)) j).coeff k := by
  induction j generalizing m k with
  | zero =>
    cases k with
    | zero =>
      subst m
      exact merge_formula_zero p A u he he' h
    | succ k =>
      rw [Nat.add_zero, merge_empty hb]
      simp [run, Polynomial.coeff_one]
  | succ j ih =>
    cases k with
    | zero =>
      subst m
      exact merge_formula_zero p A u he he' h
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        let i : Fin (m+1) := ⟨b+j, by omega⟩
        have hi : i.val = b+j := rfl
        have hr' : m = r+k := by omega
        have hk : b ≤ i.val := by omega
        have hao : Monotone (A ∘ i.succAbove) := ha.comp (Fin.strictMono_succAbove i).monotone
        have hlo (l : Fin m) (hl : l.val < b+j) : i.succAbove l = l.castSucc :=
          Fin.succAbove_of_castSucc_lt i l hl
        have hb' : ∀ l : Fin m, l.val < b → (A ∘ i.succAbove) l < e := by
          intro l hl
          rw [Function.comp_apply, hlo l (by omega)]
          exact hb _ hl
        have heo : ∀ l : Fin m, b ≤ l.val → (A ∘ i.succAbove) l = e := by
          intro l hl
          apply he
          by_cases hx : l.val < b+j
          · rw [hlo l hx]; exact hl
          · have hh := (Fin.lt_succAbove_iff_le_castSucc i l).mpr (show i.val ≤ l.val by omega)
            omega
        have h' : ∀ l : Fin m, l.val < b+j →
            (A ∘ i.succAbove) l = a l.val ∧ (u ∘ i.succAbove) l = v l.val := by
          intro l hl
          rw [Function.comp_apply, Function.comp_apply, hlo l hl]
          exact h l.castSucc (show l.val < _ by omega)
        have hstep := ih (A ∘ i.succAbove) (u ∘ i.succAbove) hr' (by omega) hao
          (fun l ↦ hA _) hb' heo h'
        have horig := ih A u hr (by omega) ha hA hb he (fun l hl ↦ h l (by omega))
        have hs := split_merge (t := t) (k := k) hA (he i hk) (fun c ↦ weight p A u c t)
        rw [hi] at hs
        rw [← Nat.add_assoc b j 1, hs, horig,
          sum_congr rfl (fun c hc ↦ merge_put_factor p hc hA ha (he i hk) hr'
            (fun l hl ↦ h l (by omega))), ← sum_mul, ← sum_mul, ← sum_mul, hstep, hi]
        let g := fun l ↦ factor p a v e r (b+l)
        rw [show run g (j+1) = run g j * lin (g j) from prod_range_succ _ _, lin_coeff,
          correction, correction, sum_range_succ, pow_add, pow_succ (p.T^(e+1))]
        dsimp only [g]
        ring

/-- Formula (9.2). The factors use the original dimension, and the
correction removes one power of q^e for each pair of selected indices. -/
theorem merge_sum (hz : p.z ≠ 0) (a : ℕ → ℕ) (v : ℕ → ℂ)
    (hm : b ≤ m) (hk : k ≤ m-b)
    (ha : ∀ i j, i ≤ j → j < m → a i ≤ a j)
    (hb : ∀ i < b, a i < e) (he : ∀ i, b ≤ i → i < m → a i = e) :
    (∑ c ∈ merge (fun i : Fin m ↦ a i.val) t e m k,
      weight p (fun i ↦ a i.val) (fun i ↦ v i.val) c t) =
    (correction p e k)⁻¹ * p.T^(k*(e+1)) *
      (run (fun l ↦ factor p a v e (m-1) (b+l)) (m-b)).coeff k *
      capped p a v (m-k) t e := by
  have hA (i : Fin m) : a i.val ≤ e := by
    rcases lt_or_ge i.val b with hi|hi
    · exact (hb _ hi).le
    exact (he _ hi i.isLt).le
  have hs := merge_formula (t := t) (a := a) (v := v) (j := m-b) p
    (fun i : Fin m ↦ a i.val) (fun i ↦ v i.val) (show m = m-k+k by omega) (by omega)
    (fun _ j hij ↦ ha _ _ hij j.isLt) hA (fun i hi ↦ hb _ hi) (fun i hi ↦ he _ hi i.isLt)
    (fun l hl hl' ↦ he _ hl (by omega)) (fun _ _ ↦ ⟨rfl,rfl⟩)
  rw [Nat.add_sub_of_le hm] at hs
  have hc : correction p e k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero 2 hz))
  rw [hs, factor_rescale p _ _ _ _ _ (show k ≤ m by omega), mul_comm k, pow_mul]
  generalize correction p e k = z at *
  field_simp

variable {p} {q : ℝ}

/-- Corollary 10.1 concerns the coefficient extracted in (9.2), independently
of possible zeros of the capped sum. -/
theorem merge_coeff_zero_iff (a : ℕ → ℕ) (v : ℕ → ℂ)
    (hq : 1 < q) (hp : p.q = (q:ℂ)) (hpi : p.pi ≠ 0) (hg : p.g^4 = 1)
    (hu : ∀ i < m, v i ^ 2 = 1) (hk0 : 0 < k) (hk : k ≤ m-b)
    (he : ∀ i, b ≤ i → i < m → a i = e) :
    (run (fun l ↦ factor p a v e (m-1) (b+l)) (m-b)).coeff k = 0 ↔
      criterion (fun l ↦ v (b+l)) (count a e b) (m-b) k :=
  factor_run_iff hq hp hpi hg (fun i hi ↦ hu i (by omega))
    (fun i hi ↦ he _ (by omega) (by omega)) (hk0.trans_le hk) hk

/-- With nonzero T there are precisely two sources of vanishing, including
vanishing of the remaining sum in dimension m-k. -/
theorem merge_sum_zero_iff (a : ℕ → ℕ) (v : ℕ → ℂ)
    (hq : 1 < q) (hp : p.q = (q:ℂ)) (hpi : p.pi ≠ 0) (hg : p.g^4 = 1) (hT : p.T ≠ 0)
    (hu : ∀ i < m, v i ^ 2 = 1) (hk0 : 0 < k) (hk : k ≤ m-b)
    (ha : ∀ i j, i ≤ j → j < m → a i ≤ a j)
    (hb : ∀ i < b, a i < e) (he : ∀ i, b ≤ i → i < m → a i = e) :
    (∑ c ∈ merge (fun i : Fin m ↦ a i.val) t e m k,
      weight p (fun i ↦ a i.val) (fun i ↦ v i.val) c t) = 0 ↔
    criterion (fun l ↦ v (b+l)) (count a e b) (m-b) k ∨ capped p a v (m-k) t e = 0 := by
  have hq0 : p.q ≠ 0 := hp.trans_ne (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne')
  have hz : p.z ≠ 0 := fun h ↦ hq0 (by simp [Params.q, h])
  have hc : (correction p e k)⁻¹ * p.T^(k*(e+1)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ hq0))) (pow_ne_zero _ hT)
  rw [merge_sum p hz a v (by omega) hk ha hb he, mul_eq_zero, mul_eq_zero,
    or_iff_right hc, merge_coeff_zero_iff a v hq hp hpi hg hu hk0 hk he]

end RamifiedSiegelSeries.Insertion.Peak

module

public import RamifiedSiegelSeries.InsertionCancellation

/-!
# Cancellation in an arbitrary run of tied exponents

This is the coefficient test for the product in (2.22). Input consists
of the adjacent ratios displayed after that formula, the unit signs and
a nonzero initial scale. The proof pairs all eligible linear factors,
retaining both endpoints in the exceptional parity. The statement does
not assume a factorization or a formula for the last weight.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Cancellation
open Polynomial Finset

variable {q : ℝ} {ε : ℂ} {s u : ℕ → ℂ} {v w D k : ℕ}

/-- Zero-based form of the adjacent ratio. Only the indicated finite
interval of values is used. -/
structure Adjacent (q ε : ℂ) (s u : ℕ → ℂ) (w v : ℕ) : Prop where
  eps : ε^2 = 1
  units : ∀ i < v, s i ^ 2 = 1
  step : ∀ i, i+1 < v → u (i+1) = u i *
    (if (w+i)%2 = 0 then -1 else -q * ε * s i * s (i+1))

def run (u : ℕ → ℂ) (v : ℕ) : ℂ[X] := ∏ i ∈ range v, lin (u i)

private theorem one_pair (u : ℂ) : lin u * lin (-u) = 1 - C (u^2) * X^2 := by
  rw [lin, lin, map_neg, map_pow]
  ring

private theorem run_step (u : ℕ → ℂ) (v : ℕ) :
    run u (v+1) = run u v * lin (u v) := prod_range_succ _ _

private theorem sq_step (h : Adjacent q ε s u w v) (i : ℕ) (hi : i+1 < v) :
    u (i+1)^2 = u i ^ 2 * (if (w+i)%2 = 0 then 1 else (q:ℂ)^2) := by
  rw [h.step i hi, mul_pow]
  split
  · simp
  · simp only [mul_pow, neg_sq, h.eps, h.units i (by omega), h.units (i+1) hi, mul_one]

private theorem even_weight (h : Adjacent q ε s u w v) (h0 : u 0 = 1)
    (j : ℕ) (hj : 2*j < v) : u (2*j)^2 = (q:ℂ)^(2*j) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [Nat.mul_succ, sq_step h _ (by omega), sq_step h _ (by omega),
      ih (by omega), pow_add _ (2*j)]
    split_ifs <;> first | omega | ring1

private theorem odd_weight (h : Adjacent q ε s u w v) (h0 : u 0 = 1)
    (hw : w%2 = 1) (j : ℕ) (hj : 2*j+1 < v) :
    u (2*j+1)^2 = (q:ℂ)^2 * (q:ℂ)^(2*j) := by
  rw [sq_step h _ hj, even_weight h h0 _ (by omega), ite_eq_right (by omega), mul_comm]

private theorem even_pairs (h : Adjacent q ε s u w v) (h0 : u 0 = 1)
    (hw : w%2 = 0) (hd : 2*D ≤ v) : run u (2*D) = pairs q 1 D := by
  induction D with
  | zero => simp [pairs, run]
  | succ d ih =>
    rw [Nat.mul_succ, run_step, run_step, ih (by omega), mul_assoc, h.step (2*d) (by omega),
      ite_eq_left (by omega), mul_neg, mul_one, one_pair, even_weight h h0 _ (by omega)]
    simp [pairs, prod_range_succ]

private theorem odd_pairs (h : Adjacent q ε s u w v) (h0 : u 0 = 1)
    (hw : w%2 = 1) (hd : 2*D+1 ≤ v) :
    run u (2*D+1) = pairs q ((q:ℂ)^2) D * lin 1 := by
  induction D with
  | zero => simp [pairs, run, h0]
  | succ d ih =>
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega, run_step, run_step, ih (by omega),
      mul_assoc, h.step (2*d+1) (by omega), ite_eq_left (by omega), mul_neg, mul_one, one_pair,
      odd_weight h h0 hw _ (by omega), pairs, pairs, prod_range_succ]
    ac_rfl

/-- Product of the unit signs, with the sign of the quadratic character at −1. -/
def endSign (ε : ℂ) (s : ℕ → ℂ) (D : ℕ) : ℂ :=
  -(ε^D) * ∏ i ∈ range (2*D), s i

private theorem end_sq (h : Adjacent q ε s u w v) (hd : 2*D ≤ v) :
    endSign ε s D ^ 2 = 1 := by
  rw [endSign, mul_pow, neg_sq, ← prod_pow, ← pow_mul, Nat.mul_comm D 2, pow_mul, h.eps,
    one_pow, one_mul]
  exact prod_eq_one fun i hi ↦ h.units _ ((mem_range.mp hi).trans_le hd)

private theorem end_weight (h : Adjacent q ε s u w v) (h0 : u 0 = 1)
    (hw : w%2 = 1) (hd : 2*(D+1) ≤ v) :
    u (2*D+1) = endSign ε s (D+1) * (q:ℂ)^(D+1) := by
  induction D with
  | zero =>
    rw [Nat.mul_zero, h.step 0 (by omega), h0, ite_eq_right (by omega)]
    simp [endSign, prod_range_succ]
    ring
  | succ d ih =>
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega, h.step _ (by omega), h.step _ (by omega),
      ite_eq_left (show (w+(2*d+1))%2 = 0 by omega),
      ite_eq_right (show ¬(w+(2*d+1+1))%2 = 0 by omega), ih (by omega)]
    unfold endSign
    rw [Nat.mul_succ 2 (d+1), prod_range_succ, prod_range_succ, Nat.mul_succ 2 d,
      pow_succ ε (d+1), pow_succ (q:ℂ) (d+1)]
    ring

private theorem end_pairs (h : Adjacent q ε s u w (2*(D+1))) (h0 : u 0 = 1)
    (hw : w%2 = 1) : run u (2*(D+1)) = twoEnds q (endSign ε s (D+1)) (D+1) := by
  rw [Nat.mul_succ, run_step, odd_pairs h h0 hw (by omega), end_weight h h0 hw le_rfl,
    twoEnds, Nat.add_sub_cancel]


/-- The two alternatives of Theorem 2.16 or Corollary 10.1. -/
def criterion (s : ℕ → ℂ) (w v k : ℕ) : Prop :=
  (w%2 = 0 ∧ v%2 = 0 ∧ k%2 = 1) ∨
  (w%2 = 1 ∧ 4 ∣ v ∧ k = v/2 ∧ (∏ i ∈ range v, s i) = -1)

private theorem end_one (he : ε^2 = 1) (hD : D%2 = 0) :
    endSign ε s D = 1 ↔ (∏ i ∈ range (2*D), s i) = -1 := by
  have hs : ε^D = 1 := by
    rw [show D = 2*(D/2) by omega, pow_mul, he, one_pow]
  rw [endSign, hs, neg_one_mul, neg_eq_iff_eq_neg]

private theorem even_run (hq : 1 < q) (h : Adjacent q ε s u w (2*(D+1)))
    (h0 : u 0 = 1) (hk : k ≤ 2*(D+1)) :
    (run u (2*(D+1))).coeff k = 0 ↔ criterion s w (2*(D+1)) k := by
  by_cases hw : w%2 = 0
  · rw [even_pairs h h0 hw le_rfl, pairs_iff hq one_ne_zero hk, criterion]
    omega
  · have hw' : w%2 = 1 := by omega
    rw [end_pairs h h0 hw', two_ends hq (by omega) (end_sq h le_rfl) hk, criterion]
    constructor
    · rintro ⟨hs,hk,hd⟩
      exact Or.inr ⟨hw', by omega, by omega, (end_one h.eps hd).mp hs⟩
    · rintro (⟨he,_⟩|⟨_,hd,hk,hs⟩)
      · contradiction
      · exact ⟨(end_one h.eps (by omega)).mpr hs, by omega, by omega⟩

private theorem odd_run (hq : 1 < q) (h : Adjacent q ε s u w (2*D+1))
    (h0 : u 0 = 1) (hk : k ≤ 2*D+1) :
    (run u (2*D+1)).coeff k = 0 ↔ criterion s w (2*D+1) k := by
  refine iff_of_false ?_ (by unfold criterion; omega)
  have hq0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  by_cases hw : w%2 = 0
  · have hne : u (2*D) ≠ 0 := by
      intro hz
      have ht := even_weight h h0 D (by omega)
      rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
      exact (pow_ne_zero _ hq0) ht.symm
    rw [run_step, even_pairs h h0 hw (by omega)]
    exact one_end hq one_ne_zero hne hk
  · rw [odd_pairs h h0 (by omega) le_rfl]
    exact one_end hq (pow_ne_zero _ hq0) one_ne_zero hk

private theorem normalized (hq : 1 < q) (h : Adjacent q ε s u w v)
    (h0 : u 0 = 1) (hv : 0 < v) (hk : k ≤ v) :
    (run u v).coeff k = 0 ↔ criterion s w v k := by
  by_cases he : v%2 = 0
  · have heq : v = 2*((v/2-1)+1) := by omega
    rw [heq] at h hk ⊢
    exact even_run hq h h0 hk
  · have heq : v = 2*(v/2)+1 := by omega
    rw [heq] at h hk ⊢
    exact odd_run hq h h0 hk

/-- Exact zero criterion for the elementary symmetric coefficient in the
product of all v linear factors, under the displayed adjacent ratio alone.
In particular the initial scale need not be real. -/
theorem run_iff (hq : 1 < q) (h : Adjacent q ε s u w v)
    (h0 : u 0 ≠ 0) (hv : 0 < v) (hk : k ≤ v) :
    (run u v).coeff k = 0 ↔ criterion s w v k := by
  let a : ℕ → ℂ := fun i ↦ u i / u 0
  have ha : Adjacent q ε s a w v := by
    refine ⟨h.eps, h.units, fun i hi ↦ ?_⟩
    dsimp only [a]
    rw [h.step i hi, mul_div_right_comm]
  have he : run u v = (run a v).comp (C (u 0) * X) := by
    unfold run
    rw [Polynomial.prod_comp]
    apply prod_congr rfl
    intro i _
    rw [lin, lin, add_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
    simp [a, h0]
  rw [he, coeff_rescale_zero _ h0]
  exact normalized hq ha (div_self h0) hv hk

end RamifiedSiegelSeries.Insertion.Cancellation

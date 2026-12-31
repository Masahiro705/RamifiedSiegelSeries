module

public import RamifiedSiegelSeries.RevWeight
public import RamifiedSiegelSeries.FullSeries
public import RamifiedSiegelSeries.OddRowShift
public import RamifiedSiegelSeries.Intertwiner

/-!
# First-row identities for the reversed kernel

Use the original index `J` and reversed index `R = N-J`. The normalization
is immediate at `R = 0` after matching the two growing shifted factorials.
The recurrence then trades two reversed steps for one step in the original
weight, in both parities.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

open Finset

namespace FullEdge

def coeff (q v w : ℂ) (N J : ℕ) : ℂ :=
  let b := (q ^ 2)⁻¹
  b ^ J * cPoch b (q ^ (2 * N)) J * cPoch b v J /
    (cPoch b b J * cPoch b w J)

def scalar (q v w : ℂ) (N : ℕ) : ℂ :=
  cPoch ((q ^ 2)⁻¹) w N / (v ^ N * cPoch (q ^ 2) (1 / v) N)

private theorem pow_ne {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    (q : ℂ) ^ k ≠ 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
  exact (one_lt_pow₀ hq hk.ne').ne'

private theorem positive_poch {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    cPoch (((q : ℂ) ^ 2)⁻¹) (1 / (q : ℂ) ^ m) N ≠ 0 := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  refine prod_ne_zero_iff.mpr fun r _ ↦ ?_
  rw [inv_pow, ← pow_mul, one_div, ← mul_inv, ← pow_add]
  exact sub_ne_zero.mpr (by simpa using (pow_ne hq (show 0 < m + 2 * r by omega)))

private theorem diagonal {q v : ℂ} (hq : q ≠ 0) (hv : v ≠ 0) (N : ℕ) :
    ((q ^ 2)⁻¹) ^ N * cPoch ((q ^ 2)⁻¹) (q ^ (2 * N)) N * cPoch ((q ^ 2)⁻¹) v N =
      (v ^ N * cPoch (q ^ 2) (1 / v) N) * cPoch ((q ^ 2)⁻¹) ((q ^ 2)⁻¹) N := by
  unfold cPoch
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : Normalization.poch ((q ^ 2)⁻¹) (q ^ (2 * (N + 1))) (N + 1) =
        Normalization.poch ((q ^ 2)⁻¹) (q ^ (2 * N)) N * (1 - q ^ (2 * (N + 1))) := by
      unfold Normalization.poch
      rw [prod_range_succ']
      simp only [pow_zero, mul_one]
      congr 1
      refine prod_congr rfl fun r _ ↦ ?_
      rw [Nat.mul_succ, pow_add, pow_succ _ r]
      field_simp
    rw [hs, Normalization.poch_succ, Normalization.poch_succ, Normalization.poch_succ,
      pow_succ _ N, pow_succ v]
    have hr :
        (q ^ 2)⁻¹ * (1 - q ^ (2 * (N + 1))) * (1 - v * ((q ^ 2)⁻¹) ^ N) =
        v * (1 - 1 / v * (q ^ 2) ^ N) * (1 - (q ^ 2)⁻¹ * ((q ^ 2)⁻¹) ^ N) := by
      rw [Nat.mul_succ, pow_add, pow_mul, inv_pow]
      field_simp
      ring
    calc
      _ = (((q ^ 2)⁻¹) ^ N * Normalization.poch ((q ^ 2)⁻¹) (q ^ (2 * N)) N *
        Normalization.poch ((q ^ 2)⁻¹) v N) *
        ((q ^ 2)⁻¹ * (1 - q ^ (2 * (N + 1))) * (1 - v * ((q ^ 2)⁻¹) ^ N)) := by ring
      _ = _ := by rw [ih, hr]; ring

private theorem init {q : ℝ} {v w : ℂ} {N : ℕ} (hq : 1 < q) (hv : v ≠ 0)
    (hw : cPoch (((q : ℂ)^2)⁻¹) w N ≠ 0)
    (hreg : ∀ k : ℕ, k < N → 1 - v * ((q : ℂ)^2)⁻¹ ^ k ≠ 0) :
    scalar q v w N * coeff q v w N N = 1 := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hb : cPoch (((q : ℂ)^2)⁻¹) (((q : ℂ)^2)⁻¹) N ≠ 0 := by
    simpa only [one_div] using positive_poch hq (show 0 < 2 by decide) N
  have hd : cPoch ((q : ℂ)^2) (1 / v) N ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun k hk ↦ ?_
    apply sub_ne_zero.mpr
    intro he
    rw [one_div, ← div_eq_inv_mul, eq_div_iff hv, one_mul] at he
    exact hreg k (mem_range.mp hk) (by rw [he, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hq0)), sub_self])
  unfold coeff scalar
  dsimp only
  rw [diagonal hq0 hv]
  rw [div_mul_div_comm, mul_left_comm, mul_comm (cPoch _ w _), div_self (mul_ne_zero (mul_ne_zero (pow_ne_zero N hv) hd) (mul_ne_zero hb hw))]

private def ratio (q v w a x : ℂ) : ℂ :=
  ((q^2)⁻¹ * (1-a*x⁻¹) * (1-v*x⁻¹)) / ((1-(q^2)⁻¹*x⁻¹)*(1-w*x⁻¹))

private def backRatio (q t Q y : ℂ) : ℂ :=
  (Q/y-1)/(Q-Q/(y*q)) * ((Q/(y*q)-1)/(Q-Q/(y*q*q))) * ((1-q*y)/(1-q*t*y))

private lemma ratio_product {q v p x y w : ℂ} (hq : q ≠ 0) (hp : p ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hpq : p = 1 ∨ p = q) (hw : w = 1 / (q * p^2))
    (hz : 1-v*x⁻¹ ≠ 0)
    (hb : 1-(q^2)⁻¹*x⁻¹ ≠ 0) (hc : 1-w*x⁻¹ ≠ 0)
    (hy₁ : q*y-1 ≠ 0) (hy₂ : q^2*y-1 ≠ 0) :
    ratio q v w (q^2*x*y) x *
      backRatio q (v*p*q/(p*(q^2*x*y))) (p*(q^2*x*y)) y = 1 := by
  unfold ratio backRatio
  have hd : p*(q^2*x*y)-p*(q^2*x*y)/(y*q) = p*q*x*(q*y-1) := by field_simp
  have he : p*(q^2*x*y)-p*(q^2*x*y)/(y*q*q) = p*x*(q^2*y-1) := by field_simp
  have hf : q*(v*p*q/(p*(q^2*x*y)))*y = v*x⁻¹ := by field_simp
  rw [hd, he, hf, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  have hne := mul_ne_zero (mul_ne_zero hb hc)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hq) hx) hy₁)
      (mul_ne_zero (mul_ne_zero hp hx) hy₂)) hz)
  rw [div_eq_iff hne, one_mul, hw]
  rcases hpq with h | h <;> rw [h] <;> field_simp <;> ring

private theorem coeff_succ (q v w : ℂ) (N J : ℕ) :
    coeff q v w N (J+1) = coeff q v w N J * ratio q v w (q^(2*N)) (q^(2*J)) := by
  simp only [coeff, cPoch, ratio, Normalization.poch_succ, pow_succ _ J, inv_pow, ← pow_mul,
    div_mul_div_comm]
  congr 1 <;> ring

private theorem rev_step (q : ℝ) (t : ℂ) (n R : ℕ) :
    revWeight q n (2 * (R+1)) * headFactor q t (R+1) =
    revWeight q n (2*R) * headFactor q t R *
      backRatio q t ((q : ℂ)^n) ((q : ℂ)^(2*R)) := by
  rw [Nat.mul_succ, revWeight_succ, revWeight_succ, pow_succ _ (2*R+1), pow_succ _ (2*R)]
  simp only [headFactor, cPoch, backRatio, Normalization.poch_succ, ← pow_mul, div_eq_mul_inv,
    mul_inv]
  ring

theorem bridge {q : ℝ} {u p w : ℂ} {n N J R : ℕ} (hq : 1 < q) (hu : u ≠ 0)
    (hpq : p = 1 ∨ p = q) (hw : w = 1 / (q * p^2))
    (hdeg : (q : ℂ)^n = p * (q : ℂ)^(2*N))
    (hs : cPoch (((q : ℂ)^2)⁻¹) w N ≠ 0) (hj : J + R = N)
    (hreg : ∀ k : ℕ, k < N → 1 - q * (u*q/(q : ℂ)^n) * ((q : ℂ)^2)^k ≠ 0) :
    revWeight q n (2*R) * headFactor q (u*q/(q : ℂ)^n) R =
      scalar q (u/p) w N * coeff q (u/p) w N J := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hp : p ≠ 0 := hpq.elim (fun h ↦ h.trans_ne one_ne_zero) (fun h ↦ h.trans_ne hq0)
  have hv (k : ℕ) (hk : k < N) : 1 - u/p * (((q : ℂ)^2)⁻¹)^k ≠ 0 := by
    let r := N - (k + 1)
    have he : q * (u*q/(q : ℂ)^n) * ((q : ℂ)^2)^r = u/p * (((q : ℂ)^2)⁻¹)^k := by
      rw [hdeg, pow_mul, show N = k + r + 1 by unfold r; omega, pow_succ, pow_add, inv_pow]
      field_simp
    rw [← he]
    exact hreg r (by unfold r; omega)
  induction R generalizing J with
  | zero =>
    rw [show J = N by omega, init hq (div_ne_zero hu hp) hs hv]
    simp [headFactor, cPoch]
  | succ R ih =>
    have hs' : cPoch (((q : ℂ)^2)⁻¹) (((q : ℂ)^2)⁻¹) N ≠ 0 := by
      simpa only [one_div] using positive_poch hq (show 0 < 2 by decide) N
    have hh (z : ℂ) (hn : cPoch (((q : ℂ)^2)⁻¹) z N ≠ 0) :
        1 - z * ((q : ℂ)^(2*J))⁻¹ ≠ 0 := by
      rw [pow_mul, ← inv_pow]
      exact prod_ne_zero_iff.mp hn J (mem_range.mpr (by omega))
    have h₁ : q * (q : ℂ)^(2*R) - 1 ≠ 0 := by
      rw [← pow_succ']
      exact sub_ne_zero.mpr (pow_ne hq (by omega))
    have h₂ : (q : ℂ)^2 * (q : ℂ)^(2*R) - 1 ≠ 0 := by
      rw [← pow_add]
      exact sub_ne_zero.mpr (pow_ne hq (by omega))
    have hz := hv J (by omega)
    rw [inv_pow, ← pow_mul] at hz
    have hh' := ratio_product hq0 hp (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)
      hpq hw hz (hh _ hs') (hh _ hs) h₁ h₂
    rw [div_mul_cancel₀ _ hp, ← pow_add, ← pow_add,
      show 2 + 2 * J + 2 * R = 2 * N by omega, ← hdeg] at hh'
    rw [rev_step, ih (J := J+1) (by omega), coeff_succ, mul_assoc, mul_assoc, hh', mul_one]

private theorem even_coeff {q : ℝ} (hq : 1 < q) (u : ℂ) (N J : ℕ) :
    coeff q u (1 / (q : ℂ)) N J =
      weight q N J * (cPoch (base q) u J / cPoch (base q) (grid q N / q : ℝ) J) := by
  have hd : cPoch (base q) ((grid q N : ℂ)/q) J ≠ 0 := by
    rw [← Complex.ofReal_div, ← ofReal_poch]
    exact Complex.ofReal_ne_zero.mpr (odd_poch_ne hq N J)
  simp only [coeff, weight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_poch,
    Complex.ofReal_one]
  rw [show (↑(base q) : ℂ) = ((q : ℂ)^2)⁻¹ by simp [base],
    show (↑(grid q N) : ℂ) = (q : ℂ)^(2*N) by simp [grid, pow_mul]] at hd ⊢
  rw [div_mul_div_comm, mul_assoc _ (cPoch _ (_ / (q : ℂ)) _) (cPoch _ u _),
    mul_comm (cPoch _ (_ / (q : ℂ)) _) (cPoch _ u _), ← mul_assoc, mul_div_mul_right _ _ hd,
    mul_comm (cPoch _ (1 / (q : ℂ)) _)]

private theorem odd_coeff {q : ℝ} (hq : 1 < q) (u : ℂ) (N J : ℕ) :
    coeff q (u/q) (1 / (q : ℂ)^3) N J =
      oddWeight q N J * (cPoch (base q) (u/q) J / cPoch (base q) (grid q N / q : ℝ) J) := by
  have hd : cPoch (base q) ((grid q N : ℂ)/q) J ≠ 0 := by
    rw [← Complex.ofReal_div, ← ofReal_poch]
    exact Complex.ofReal_ne_zero.mpr (odd_poch_ne hq N J)
  simp only [coeff, oddWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_poch,
    Complex.ofReal_one]
  rw [show (↑(base q) : ℂ) = ((q : ℂ)^2)⁻¹ by simp [base],
    show (↑(grid q N) : ℂ) = (q : ℂ)^(2*N) by simp [grid, pow_mul]] at hd ⊢
  rw [div_mul_div_comm, mul_assoc _ (cPoch _ (_ / (q : ℂ)) _) (cPoch _ (u/q) _),
    mul_comm (cPoch _ (_ / (q : ℂ)) _) (cPoch _ (u/q) _), ← mul_assoc, mul_div_mul_right _ _ hd]

theorem odd_scalar {q u : ℂ} (hq : q ≠ 0) (N : ℕ) :
    scalar q (u/q) (1 / q^3) N = oddScalar q u N := by
  rw [scalar, oddScalar, oddScalar_reverse hq, one_div (u/q), inv_div, ← div_div, div_eq_inv_mul _ ((u/q)^N),
    ← inv_pow (u/q), inv_div, div_pow, div_eq_mul_inv (q ^ N), ← inv_pow u]

end FullEdge

open FullEdge

theorem revWeight_even {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) {N J R : ℕ} (hj : J + R = N)
    (hreg : ∀ k : ℕ, k < N → 1 - q * (u*q/(q : ℂ)^(2*N)) * ((q : ℂ)^2)^k ≠ 0) :
    revWeight q (2*N) (2*R) * headFactor q (u*q/(q : ℂ)^(2*N)) R =
      cEvenScalar q u N * weight q N J *
        (cPoch (base q) u J / cPoch (base q) (grid q N / q : ℝ) J) := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hw : cPoch (((q : ℂ)^2)⁻¹) (1 / (q : ℂ)) N ≠ 0 := by
    simpa using positive_poch hq (show 0 < 1 by decide) N
  rw [bridge hq hu (p := 1) (.inl rfl) (by simp) (by simp) hw hj hreg, div_one,
    even_coeff hq, mul_assoc (cEvenScalar _ _ _), cEvenScalar, Normalization.evenScalar_eq hq0 hu]
  rfl

theorem revWeight_odd {q : ℝ} {u : ℂ} (hq : 1 < q) (hu : u ≠ 0) {N J R : ℕ} (hj : J + R = N)
    (hreg : ∀ k : ℕ, k < N → 1 - q * (u*q/(q : ℂ)^(2*N+1)) * ((q : ℂ)^2)^k ≠ 0) :
    revWeight q (2*N+1) (2*R) * headFactor q (u*q/(q : ℂ)^(2*N+1)) R =
      oddScalar q u N * oddWeight q N J *
        (cPoch (base q) (u/q) J / cPoch (base q) (grid q N / q : ℝ) J) := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hw := positive_poch hq (show 0 < 3 by decide) N
  rw [bridge hq hu (.inr rfl) (by rw [← pow_succ']) (pow_succ' _ _) hw hj hreg,
    odd_coeff hq, odd_scalar hq0, mul_assoc (oddScalar _ _ _)]

end RamifiedSiegelSeries

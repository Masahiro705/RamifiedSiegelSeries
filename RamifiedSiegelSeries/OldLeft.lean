module

public import RamifiedSiegelSeries.OldK
public import RamifiedSiegelSeries.OldJ

/-!
# Extending the left shift to the boundary

At column zero the lower coefficient is zero, so the action of the
operator does not see the value of the missing column. We choose that
value by the same shift identity as in the interior. This preserves the
summation step for the telescoping proof.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old

variable {q u : ℝ} {N i j k : ℕ}

def prev (q u : ℝ) (N i j k : ℕ) : ℝ :=
  let a := grid q N
  let x := grid q i
  let y := grid q j
  let z := base q ^ k
  if j = 0 then
    (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y)/(y-a*q^2*z) * oldHyp q u N i j k
  else oldHyp q u N i (j-1) k

private lemma endpoint_gap (hq : 1 < q) (hk : k ≤ N) :
    grid q 0 - grid q N * q^2 * base q^k ≠ 0 := by
  rw [mul_comm (grid q N), ← Kernel.grid_succ, Kernel.base_pow, ← div_eq_mul_inv]
  exact sub_ne_zero.mpr fun h => (Kernel.grid_lt hq (Nat.lt_succ_of_le hk)).ne
    (by simpa [grid] using (eq_div_iff (Kernel.grid_pos hq k).ne').mp h)

lemma prev_left (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (hi : i < N)
    (hj : j ≤ N) (hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (y-a*q^2*z) * prev q u N i j k =
      (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * oldHyp q u N i j k := by
  by_cases h : j = 0
  · subst j
    simp only [prev, ite_true]
    rw [← mul_assoc, mul_div_cancel₀ _ (endpoint_gap hq hk)]
  · simp only [prev, ite_eq_right h]
    exact left hq hu hu0 hi hj hk (Nat.pos_of_ne_zero h)

lemma prev_lower (_hq : 1 < q) (_hu : Generic q u) (_hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (_hk : k ≤ N) :
    let y := grid q j
    (y-1)*(y/q-1)*oldHyp q u N i (j-1) k = (y-1)*(y/q-1)*prev q u N i j k := by
  by_cases h : j = 0
  · simp [h, grid]
  · simp [prev, h]

private lemma ghost_scalar {s t y F H w A B : ℝ} (hs : y - s ≠ 0) (ht : y - t ≠ 0) :
    A*(t-y)/B/(y-s) * (F*(w*(y-s)/(y-t))*H) = -(A/B)*F*w*H := by
  rw [show t-y = -(y-t) by ring]
  field_simp

private lemma ghost (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (i : ℕ) (hk : k < N) :
    let a := grid q N
    let x := grid q i
    let y := grid q 0
    let z := base q ^ k
    C q a (base q^(k+1))*prev q u N i 0 (k+1) =
      F q u a z * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * prev q u N i 0 k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have h₁ : grid q 0 - grid q N * base q ^ k ≠ 0 := by
    rw [Kernel.base_pow, ← div_eq_mul_inv]
    exact sub_ne_zero.mpr fun h => (Kernel.grid_lt hq hk).ne
      (by simpa [grid] using (eq_div_iff (Kernel.grid_pos hq k).ne').mp h)
  have h₂ : grid q 0 - grid q N * grid q i * base q ^ k / q ≠ 0 :=
    sub_ne_zero.mpr fun h => old_gap hq N i 0 k (sub_eq_zero.mpr
      (by simpa only [mul_comm q] using ((eq_div_iff hq0).mp h).symm))
  have h₃ : grid q 0 - grid q N * q * grid q i * base q ^ k ≠ 0 := by
    intro h
    have he := old_gap hq N (i+1) 0 k
    rw [Kernel.grid_succ] at he
    exact he (by linear_combination -q * h)
  have ht : grid q N * q * grid q i * base q ^ (k+1) =
      grid q N * grid q i * base q ^ k / q := by
    rw [pow_succ, base]
    field_simp
  have hs : grid q N * q ^ 2 * base q ^ (k+1) = grid q N * base q ^ k := by
    rw [pow_succ (base q) k, base]
    field_simp
  simp only [prev, ite_true, ht, hs]
  rw [mul_left_comm (C _ _ _), step hq hu hu0 i 0 hk, ghost_scalar h₁ h₂]
  rw [mul_left_comm (F _ _ _ _ * _), ghost_scalar (endpoint_gap hq hk.le) h₃]

lemma prev_step (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (hk : k < N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    C q a (base q^(k+1))*prev q u N i j (k+1) =
      F q u a z * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * prev q u N i j k := by
  cases j with
  | zero => exact ghost hq hu hu0 i hk
  | succ j =>
    have hq0 := (zero_lt_one.trans hq).ne'
    have hratio (a x y z : ℝ) :
        (1-x*z)*(q^2*y-a*q^2*z)/(q^2*y-a*q*x*z) = (1-x*z)*(y-a*z)/(y-a*x*z/q) := by
      rw [show q^2*y-a*q^2*z = q^2*(y-a*z) by ring,
        show q^2*y-a*q*x*z = q^2*(y-a*x*z/q) by field_simp,
        mul_left_comm (1-x*z), mul_div_mul_left _ _ (pow_ne_zero 2 hq0)]
    simp only [prev, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Kernel.grid_succ, hratio]
    exact step hq hu hu0 i j hk

end RamifiedSiegelSeries.Old

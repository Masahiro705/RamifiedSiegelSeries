module

public import RamifiedSiegelSeries.OldJ

/-!
# Shifts in the first row index of the original kernel

The growing terminating parameter is handled by the polynomial identity
`Kernel.x_shift`. We retain the vanishing factor on the left of the forward
shift. In particular the step at `k = i+1` requires no inverse of zero.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Old

open Finset Kernel

variable {q u : ℝ} {N i j k : ℕ}

private theorem odd_succ_ne (hq : 1 < q) (N i j k : ℕ) :
    q * grid q N * grid q i * base q ^ k - grid q j ≠ 0 := by
  have he := old_gap hq N (i + 1) j k
  rw [grid_succ] at he
  intro h
  apply he
  linear_combination q * h

private lemma odd_safe (hq : 1 < q) (N i j k : ℕ) :
    1 - q * grid q N * grid q i / grid q j * base q ^ k ≠ 0 := by
  rw [div_mul_eq_mul_div, ne_eq, sub_eq_zero, eq_div_iff (grid_pos hq j).ne', one_mul]
  exact (sub_ne_zero.mp (odd_succ_ne hq N i j k)).symm

private lemma shift_denom {v w : ℝ} (he : w * base q = v)
    (hk : 1 - w * base q ^ k ≠ 0) :
    poch (base q) w k = ((1 - w) / (1 - w * base q ^ k)) * poch (base q) v k := by
  rw [div_mul_eq_mul_div, eq_div_iff hk, mul_comm, poch_shift, he]

private lemma ratio {H J y z : ℝ} (hH : H ≠ 0) (hJ : J ≠ 0) (hy : y ≠ 0)
    (hH1 : H - 1 ≠ 0) (hJ1 : J - 1 ≠ 0) (hHy : H - y ≠ 0) (hJy : J - y ≠ 0) :
    ((1 - J⁻¹) / (1 - H⁻¹)) * ((1 - H) / (1 - H * y⁻¹)) *
        ((1 - J) / (1 - J * y⁻¹))⁻¹ * ((1 - J / y) / (1 - J / y * z))⁻¹ =
      -(H / J * (y - J * z) / (H - y)) := by
  rw [inv_div, inv_div, show 1 - J / y = -(J - y) / y by field_simp; ring,
    show 1 - H * y⁻¹ = -(H - y) / y by field_simp; ring,
    show 1 - H⁻¹ = (H - 1) / H by field_simp,
    show 1 - J = -(J - 1) by ring]
  field_simp
  ring

private lemma up_scalar {H J y z Q D p s e m t F f f' g : ℝ}
    (hH : H ≠ 0) (hJ : J ≠ 0) (hy : y ≠ 0)
    (hH1 : H - 1 ≠ 0) (hJ1 : J - 1 ≠ 0) (hHy : H - y ≠ 0) (hJy : J - y ≠ 0)
    (hf : (1 - D) * f' = (1 - Q) * f) :
    (1 - D) * (p * (1 - J⁻¹) / (s * (1 - H⁻¹)) *
      ((1 - H) / (1 - H * y⁻¹) * e / ((1 - J) / (1 - J * y⁻¹) * m)) *
      F * (f' * g / ((1 - J / y) / (1 - J / y * z) * t))) =
    (H / J * (y - J * z) / (H - y)) * (Q - 1) * (p / s * (e / m) * F * (f * g / t)) := by
  calc
    _ = ((1 - J⁻¹) / (1 - H⁻¹)) * ((1 - H) / (1 - H * y⁻¹)) *
        ((1 - J) / (1 - J * y⁻¹))⁻¹ * ((1 - J / y) / (1 - J / y * z))⁻¹ *
        ((1 - D) * f') * (p / s * (e / m) * F * (g / t)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
    _ = _ := by rw [ratio hH hJ hy hH1 hJ1 hHy hJy, hf]; ring

private theorem down_scalar {x y z a t t' : ℝ}
    (hq : q ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0)
    (hx : u*x-y ≠ 0) (hz : a*x*z-q*y ≠ 0)
    (ht : (1-x*z) * t = q*u*(x-1)*(y-a*x*z/q)/(a*(u*x-y)) * t') :
    (x-1)*(x/q-1)*t' = a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y)) * t := by
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (mul_ne_zero hq hu) hz)]
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha hx)] at ht
  field_simp at ht
  field_simp
  linear_combination (x-q)*ht

private lemma up_aux (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0) (N i j k : ℕ) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (1 - q^2*x*z) * oldHyp q u N (i+1) j k =
      q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * oldHyp q u N i j k := by
  dsimp only
  have hq0 := (zero_lt_one.trans hq).ne'
  have hx := (grid_pos hq i).ne'
  have hy := (grid_pos hq j).ne'
  have ha := (grid_pos hq N).ne'
  have h₁ : 1 - q*grid q N*grid q i*base q^j ≠ 0 := by
    simpa [grid] using odd_safe hq N i 0 j
  have h₂ := odd_safe hq N i j k
  have h₃ : q * grid q N * grid q i - grid q j ≠ 0 := by
    simpa using odd_succ_ne hq N i j 0
  have h₄ : q * grid q N * grid q i - 1 ≠ 0 := by
    simpa [grid] using odd_succ_ne hq N i 0 0
  have h₅ : q^2*u*grid q i - 1 ≠ 0 := by simpa [grid] using gap hu i 0
  have hs : grid q N * grid q (i+1) / q = q * grid q N * grid q i := by
    rw [grid_succ]
    field_simp
  have hd : (q * grid q N * grid q i) * base q = grid q N * grid q i / q := by
    unfold base
    field_simp
  have hd' : q * grid q N * grid q i / grid q j * base q =
      grid q N * grid q i / q / grid q j := by rw [div_mul_eq_mul_div, hd]
  have hA : 1 / (q * grid q N) * base q ^ i = (q * grid q N * grid q i)⁻¹ := by
    rw [base_pow, one_div, ← mul_inv]
  have hB : base q / u * base q ^ i = (q ^ 2 * u * grid q i)⁻¹ := by
    rw [base_pow, base, div_eq_mul_inv, mul_inv, mul_inv]
  have hC : q*u*(q^2*grid q i-1)*(grid q j-grid q N*q*grid q i*base q^k) /
      (grid q N*(q^2*u*grid q i-grid q j)) =
      (q^2*u*grid q i/(q*grid q N*grid q i) * (grid q j-q*grid q N*grid q i*base q^k) /
        (q^2*u*grid q i-grid q j)) * (q^2*grid q i-1) := by
    rw [mul_comm (grid q N) q]
    field_simp
  unfold oldHyp
  dsimp only
  rw [hC, poch_succ, poch_succ, hA, hB, u_shift hq hu, hs,
    shift_denom hd h₁, shift_denom hd' h₂, base_pow q j]
  exact up_scalar (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) hu0) hx)
    (mul_ne_zero (mul_ne_zero hq0 ha) hx) hy h₅ h₄ (gap hu i j) h₃ (x_shift hq i k)

lemma up (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (_hi : i < N) (_hj : j ≤ N) (_hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (1 - q^2*x*z) * oldHyp q u N (i+1) j k =
      q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * oldHyp q u N i j k :=
  up_aux hq hu hu0 N i j k

lemma down (hq : 1 < q) (hu : Generic q u) (hu0 : u ≠ 0)
    (_hi : i < N) (_hj : j ≤ N) (_hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (x-1)*(x/q-1)*oldHyp q u N (i-1) j k =
      a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y)) * oldHyp q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  dsimp only
  cases i with
  | zero =>
    cases k with
    | zero => simp [grid]
    | succ k =>
      have hz : poch (base q) 1 (k + 1) = 0 :=
        prod_eq_zero (mem_range.mpr (Nat.succ_pos k)) (by simp)
      simp [oldHyp, hz, show grid q 0 = 1 by simp [grid]]
  | succ i =>
    rw [Nat.add_sub_cancel]
    apply down_scalar hq0 hu0 (grid_pos hq N).ne' (sub_ne_zero.mpr (hu (i+1) j))
      (old_gap hq N (i+1) j k)
    have hs := up_aux hq hu hu0 N i j k
    dsimp only at hs
    rw [grid_succ, show grid q N * (q^2*grid q i) * base q^k / q =
      grid q N * q * grid q i * base q^k by field_simp, ← mul_assoc u, mul_comm u]
    exact hs

end RamifiedSiegelSeries.Old

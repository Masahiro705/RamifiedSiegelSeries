module
public import RamifiedSiegelSeries.OldHyper

/-! The summation step and the boundary row of the asymmetric kernel. -/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old
open Finset
variable {q u : ℝ} {N i j k : ℕ}

private theorem ratio (q a x z : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (1-a/y*z)/(1-a*x/q/y*z) = (y-a*z)/(y-a*x*z/q) := by
  rw [show 1-a/y*z = (y-a*z)/y by field_simp,
      show 1-a*x/q/y*z = (y-a*x*z/q)/y by field_simp,
      div_div_div_cancel_right₀ hy]

private theorem ratio_step {a b x y z : ℝ} (hy : y ≠ 0) (hz : z = b^k) :
    (poch b x (k+1)*poch b (a/y) (k+1)/poch b (a*x/q/y) (k+1)) =
    ((1-x*z)*(y-a*z)/(y-a*x*z/q)) * (poch b x k*poch b (a/y) k/poch b (a*x/q/y) k) := by
  rw [mul_div_assoc (1-x*z), ← ratio q a x z hy, hz]
  simp only [poch_succ, div_eq_mul_inv, mul_inv]
  ring

private theorem coeff {b a z m n p r s : ℝ} (hq : q ≠ 0) (hb : b*q^2 = 1)
    (h₁ : 1-a*z ≠ 0) (h₂ : 1-b*z ≠ 0) (h₃ : 1-a/q*z ≠ 0) :
    C q a (b*z) * (b*z*(m*(1-u*q*a*z))*(n*(1-a/(u*q)*z)) /
      (p*(1-a/q*z)*(r*(1-a*z))*(s*(1-b*z)))) =
    F q u a z * (z*m*n/(p*r*s)) := by
  have hb0 := left_ne_zero_of_mul_eq_one hb
  unfold C F
  rw [show a*q^2*(b*z) = a*z by linear_combination a*z*hb,
    show a*q*(b*z) = a/q*z by
      rw [div_mul_eq_mul_div, eq_div_iff hq]
      linear_combination a*z*hb]
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (b*b⁻¹)*((1-a*z)*(1-a*z)⁻¹)*((1-b*z)*(1-b*z)⁻¹)*((1-a/q*z)*(1-a/q*z)⁻¹)*
        ((1-u*q*a*z)*(1-a/(u*q)*z)*z⁻¹*(z*m*n*((p⁻¹*r⁻¹)*s⁻¹))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hb0, mul_inv_cancel₀ h₁, mul_inv_cancel₀ h₂,
        mul_inv_cancel₀ h₃]; ring

theorem step (hq : 1<q) (_hu : Generic q u) (_hu0 : u ≠ 0) (i j : ℕ) (hk : k < N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q^k
    C q a (base q^(k+1))*oldHyp q u N i j (k+1) =
      F q u a z * ((1-x*z)*(y-a*z)/(y-a*x*z/q)) * oldHyp q u N i j k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hb : base q*q^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq0)
  have h₁ : 1-grid q N*base q^k ≠ 0 := by
    rw [Kernel.base_pow, ← div_eq_mul_inv]
    exact sub_ne_zero.mpr (fun he =>
      (Kernel.grid_lt hq hk).ne (by simpa using (eq_div_iff (Kernel.grid_pos hq k).ne').mp he))
  have h₂ : 1-base q*base q^k ≠ 0 := by
    rw [← pow_succ', Kernel.base_pow]
    apply sub_ne_zero.mpr
    have ht : 1 < grid q (k+1) := by simpa [grid] using Kernel.grid_lt hq (Nat.succ_pos k)
    exact (inv_lt_one_of_one_lt₀ ht).ne'
  have h₃ : 1-grid q N/q*base q^k ≠ 0 := by
    rw [Kernel.base_pow, ← div_eq_mul_inv]
    exact sub_ne_zero.mpr fun he => Kernel.odd_gap hq N k
      (sub_eq_zero.mpr (by simpa using (eq_div_iff (Kernel.grid_pos hq k).ne').mp he))
  simp only [oldHyp]
  rw [ratio_step (Kernel.grid_pos hq j).ne' (rfl : base q^k = _)]
  simp only [poch_succ, pow_succ' (base q) k]
  rw [← mul_assoc, mul_left_comm (C _ _ _), coeff hq0 hb h₁ h₂ h₃]
  ring

theorem first (q u : ℝ) (N j : ℕ) :
    oldG q u N 0 j = poch (base q) u j / poch (base q) (grid q N/q) j := by
  unfold oldG
  rw [sum_eq_single 0]
  · simp [oldHyp, grid]
  · intro k _ hk
    have hz : poch (base q) (grid q 0) k = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp [grid])
    simp [oldHyp, hz]
  · simp

end RamifiedSiegelSeries.Old

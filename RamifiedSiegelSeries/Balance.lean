module

public import RamifiedSiegelSeries.Spectrum
public import RamifiedSiegelSeries.Hyper

/-!
# Detailed balance on the even rows

The reversible measure normalized at row zero is exactly the column factor
removed from the intertwining kernel. The discrete Green identity follows
by summing the difference of consecutive edge terms. Both end terms vanish.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

/-- The reversible weight with value one at the first row. -/
def weight (q : ℝ) (N i : ℕ) : ℝ :=
  (base q) ^ i * poch (base q) (grid q N) i * poch (base q) (grid q N / q) i /
    (poch (base q) (1 / q) i * poch (base q) (base q) i)

@[simp] theorem weight_zero (q : ℝ) (N : ℕ) : weight q N 0 = 1 := by
  simp [weight]

private theorem weight_step (q : ℝ) (N i : ℕ) :
    weight q N (i + 1) = weight q N i *
    (base q * (1 - grid q N * base q ^ i) * (1 - grid q N / q * base q ^ i) /
      ((1 - 1 / q * base q ^ i) * (1 - base q * base q ^ i))) := by
  unfold weight
  simp only [pow_succ, poch_succ, div_mul_div_comm]
  congr 1 <;> ring

private theorem balance_ratio {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ x) (y : ℝ) :
    ((q ^ 2)⁻¹ * (1 - y * x⁻¹) * (1 - y / q * x⁻¹) /
      ((1 - 1 / q * x⁻¹) * (1 - (q ^ 2)⁻¹ * x⁻¹))) *
      ((x * q ^ 2 - 1) * (x * q ^ 2 / q - 1)) = (y - x) * (y - x * q) := by
  have hq0 := zero_lt_one.trans hq
  have hx0 := zero_lt_one.trans_le hx
  have ha : 0 < 1 - 1 / q * x⁻¹ :=
    sub_pos.mpr ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)).trans_lt
      (div_lt_self zero_lt_one hq))
  have hb : 0 < 1 - (q ^ 2)⁻¹ * x⁻¹ :=
    sub_pos.mpr ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)).trans_lt
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by decide))))
  rw [div_mul_eq_mul_div, div_eq_iff (mul_pos ha hb).ne']
  field_simp
  ring

/-- Detailed balance holds also at the upper endpoint, where both sides vanish. -/
theorem detailed_balance {q : ℝ} (hq : 1 < q) (N i : ℕ) :
    weight q N (i + 1) * lower q (i + 1) = weight q N i * upper q N i := by
  rw [weight_step, mul_assoc]
  apply congrArg (fun x => weight q N i * x)
  unfold base lower upper
  rw [inv_pow, Nat.mul_add, Nat.mul_one, pow_add]
  simpa only [grid, ← pow_mul] using
    (balance_ratio hq (one_le_pow₀ hq.le (n := 2 * i)) (q ^ (2 * N)))

theorem upper_pos {q : ℝ} (hq : 1 < q) {N i : ℕ} (hi : i < N) : 0 < upper q N i := by
  unfold upper
  rw [← pow_succ]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_right₀ hq (by omega)))
    (sub_pos.mpr (pow_lt_pow_right₀ hq (by omega)))

theorem weight_pos {q : ℝ} (hq : 1 < q) {N i : ℕ} (hi : i ≤ N) : 0 < weight q N i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := mul_pos (ih (by omega)) (upper_pos hq (show i < N by omega))
    rw [← detailed_balance hq] at h
    exact pos_of_mul_pos_left h (lower_pos hq (Nat.succ_pos i)).le

/-- Weighted bilinear form on even rows. -/
def pairing (q : ℝ) (N : ℕ) : Vec N →ₗ[ℝ] Vec N →ₗ[ℝ] ℝ :=
  ∑ i : Fin (N + 1), weight q N i •
    (LinearMap.proj i : Vec N →ₗ[ℝ] ℝ).smulRight (LinearMap.proj i : Vec N →ₗ[ℝ] ℝ)

theorem pairing_apply (q : ℝ) (N : ℕ) (v w : Vec N) :
    pairing q N v w = ∑ i : Fin (N + 1), weight q N i * v i * w i := by
  simp only [pairing, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, smul_eq_mul, mul_assoc]

theorem pairing_symm (q : ℝ) (N : ℕ) (v w : Vec N) :
    pairing q N v w = pairing q N w v := by
  rw [pairing_apply, pairing_apply]
  exact sum_congr rfl fun i _ => mul_right_comm ..

theorem pairing_L {q : ℝ} (hq : 1 < q) (N : ℕ) (v w : Vec N) :
    pairing q N (L q N v) w = pairing q N v (L q N w) := by
  obtain ⟨f, rfl⟩ := exists_cut v
  obtain ⟨g, rfl⟩ := exists_cut w
  let edge (i : ℕ) :=
    weight q N i * lower q i * (f i * g (i - 1) - f (i - 1) * g i)
  rw [pairing_apply, pairing_apply, ← sub_eq_zero, ← sum_sub_distrib]
  trans ∑ i : Fin (N + 1), (edge (i.val + 1) - edge i.val)
  · apply sum_congr rfl
    intro i _
    rw [L_apply hq, L_apply hq]
    simp only [edge, cut, Nat.add_sub_cancel, detailed_balance hq]
    ring
  · rw [Fin.sum_univ_eq_sum_range (fun i => edge (i+1) - edge i), sum_range_sub]
    simp only [edge, detailed_balance hq]
    simp [lower, upper]

end RamifiedSiegelSeries

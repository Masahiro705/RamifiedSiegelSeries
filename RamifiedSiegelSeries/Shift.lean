module

public import RamifiedSiegelSeries.Spectrum
public import RamifiedSiegelSeries.Hyper

/-!
# Shifting the spectral parameter

The first row of the kernel, with its measure removed, is a product.
Its shift in the parameter by a factor of q² can be expressed using L.
The proof never divides by a factor depending on u. It therefore applies
also to u = 1, q², ... where the original sum has removable singularities.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset

def edge (q u : ℝ) (N i : ℕ) : ℝ :=
  poch (base q) u i / poch (base q) (grid q N / q) i

theorem odd_gap {q : ℝ} (hq : 1 < q) (N i : ℕ) : q ^ (2*N) ≠ q * q ^ (2*i) := by
  rw [← pow_succ']
  exact fun h => by have := (pow_right_strictMono₀ hq).injective h; omega

private theorem edge_succ {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    edge q u N (i+1) = q * (u - q^(2*i)) / (q^(2*N) - q * q^(2*i)) * edge q u N i := by
  have hq0 := (zero_lt_one.trans hq).ne'
  unfold edge
  rw [poch_succ, poch_succ, mul_div_mul_comm, mul_comm]
  congr 1
  simp only [base, grid, inv_pow, ← pow_mul]
  field_simp
  rw [← neg_sub, ← neg_sub _ (q^(2*N)), neg_div, div_neg]

private theorem edge_shift_succ {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    edge q (q^2*u) N (i+1) =
      q * q^(2*i) * (q^2*u - 1) / (q^(2*N) - q * q^(2*i)) * edge q u N i := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hp : poch (base q) (q^2*u) (i+1) = poch (base q) u i * (1-q^2*u) := by
    unfold poch
    rw [prod_range_succ']
    simp only [pow_zero, mul_one]
    congr 1
    apply prod_congr rfl
    intro r _
    rw [pow_succ _ r]
    unfold base
    field_simp
  unfold edge
  rw [hp, poch_succ, mul_div_mul_comm, mul_comm]
  congr 1
  simp only [base, grid, inv_pow, ← pow_mul]
  field_simp
  rw [← neg_sub, ← neg_sub _ (q^(2*N)), neg_div, div_neg]

private theorem edge_up {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    upper q N i * edge q u N (i+1) =
      (q^(2*N)-q^(2*i))*q*(u-q^(2*i)) * edge q u N i := by
  have h := sub_ne_zero.mpr (odd_gap hq N i)
  rw [edge_succ hq]
  unfold upper
  rw [mul_comm (q^(2*i)) q]
  rw [mul_comm q (q^(2*i))] at h ⊢
  field_simp

private theorem algebra_step (q a x u t : ℝ) (hq : q ≠ 0) (ha : a ≠ 0) (hx : a ≠ q*x) :
    let y := x*q^2
    let w := q*(u-x)/(a-q*x)*t
    (1-q*u)*(1-q*u/a)*(q*x*(q^2*u-1)/(a-q*x)*t) =
      (1-q*u)^2*w - q*u/a * ((y-1)*(y/q-1)*t +
        ((y-1)*(a-y/q)+(a-y)*(y*q-1))*w + (a-y)*q*(u-y)*w) := by
  dsimp only
  have h := sub_ne_zero.mpr hx
  field_simp
  ring

/-- The q²-translation formula on a vector of shifted factorials. -/
theorem edge_shift {q : ℝ} (hq : 1 < q) (u : ℝ) (N : ℕ) :
    ((1-q*u)*(1-q*u/q^(2*N))) • cut N (edge q (q^2*u) N) =
      (1-q*u)^2 • cut N (edge q u N) - (q*u/q^(2*N)) • L q N (cut N (edge q u N)) := by
  have hq0 := (zero_lt_one.trans hq).ne'
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L_apply hq]
  unfold cut
  rw [edge_up hq]
  unfold lower middle
  obtain ⟨_ | i, hi⟩ := i
  · simp [edge]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel, edge_shift_succ hq, edge_succ hq,
      Nat.mul_add, Nat.mul_one, pow_add]
    exact algebra_step q (q^(2*N)) (q^(2*i)) u (edge q u N i) hq0
      (pow_ne_zero _ hq0) (odd_gap hq N i)

theorem edge_one (q : ℝ) (N i : ℕ) : edge q 1 N i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [edge]
  | succ i =>
    have h : poch (base q) 1 (i+1) = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.succ_pos i)) (by simp)
    simp [edge, h]

end RamifiedSiegelSeries

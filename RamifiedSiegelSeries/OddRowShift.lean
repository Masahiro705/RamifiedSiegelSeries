module

public import RamifiedSiegelSeries.Shift
public import RamifiedSiegelSeries.KernelTerms

/-!
# The odd coordinates in odd degree

For degree `2N+1` the first row of the even-to-odd pairing samples coordinates
`2i+1`. The corresponding block of the squared difference operator has a new
reversible measure. The shift of the first row can be moved to a column by
summation by parts. No factor depending on the spectral parameter is cancelled.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

/-- Reversible measure on the odd coordinates of degree `2N+1`. -/
def oddWeight (q : ℝ) (N i : ℕ) : ℝ :=
  base q ^ i * poch (base q) (grid q N) i * poch (base q) (grid q N / q) i /
    (poch (base q) (base q) i * poch (base q) (1 / q^3) i)

@[simp] theorem oddWeight_zero (q : ℝ) (N : ℕ) : oddWeight q N 0 = 1 := by
  simp [oddWeight]

namespace OddRow

def down (q : ℝ) (i : ℕ) : ℝ :=
  (q*q^(2*i)-1)*(q^(2*i)-1)

def mid (q : ℝ) (N i : ℕ) : ℝ :=
  (q*q^(2*i)-1)*(q*q^(2*N)-q^(2*i)) + (q*q^(2*N)-q*q^(2*i))*(q^2*q^(2*i)-1)

def up (q : ℝ) (N i : ℕ) : ℝ :=
  q^2*(q^(2*N)-q^(2*i))*(q^(2*N)-q*q^(2*i))

/-- The `(odd, odd)` block of the square, acting on an extended sequence. -/
def act (q : ℝ) (N : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  down q i * f (i-1) + mid q N i * f i + up q N i * f (i+1)

def column (q : ℝ) (N j i : ℕ) : ℝ := P q (2*N+1) (2*i+1) j

private theorem twice {q : ℝ} (hq : 1 < q) {N j i : ℕ}
    (hj : j ≤ 2*N+1) (hi : i ≤ N) :
    act q N (column q N j) i =
      (q^(2*N+1-j)-q^j)^2 * column q N j i := by
  have ha := P_diff hq (show 2*i ≤ 2*N+1 by omega) hj
  have hb := P_diff hq (show 2*i+1 ≤ 2*N+1 by omega) hj
  rw [Nat.add_sub_cancel] at hb
  have hc :
      (q*q^(2*N)-q*q^(2*i)) *
        ((q^2*q^(2*i)-1) * P q (2*N+1) (2*i+1) j +
         (q*q^(2*N)-q^2*q^(2*i)) * P q (2*N+1) (2*(i+1)+1) j) =
      (q*q^(2*N)-q*q^(2*i)) *
        ((q^(2*N+1-j)-q^j) * P q (2*N+1) (2*i+1+1) j) := by
    by_cases he : i = N
    · simp [he]
    have hs := P_diff hq (show 2*i+1+1 ≤ 2*N+1 by omega) hj
    rw [Nat.add_sub_cancel, show 2*i+1+1+1 = 2*(i+1)+1 by omega,
      show q^(2*i+1+1) = q^2*q^(2*i) by rw [← pow_add]; congr 1; omega, pow_succ' q (2*N)] at hs
    rw [hs]
  have hd :
      (q^(2*i)-1) * P q (2*N+1) (2*(i-1)+1) j +
      (q*q^(2*N)-q^(2*i)) * P q (2*N+1) (2*i+1) j =
      (q^(2*N+1-j)-q^j) * P q (2*N+1) (2*i) j := by
    rw [pow_succ' q (2*N)] at ha
    by_cases h : i = 0
    · simpa [h] using ha
    · rw [show 2*(i-1)+1 = 2*i-1 by omega]; exact ha
  rw [pow_succ' q (2*N), pow_succ' q (2*i)] at hb
  unfold act down mid up column
  linear_combination (q*q^(2*i)-1)*hd + hc + (q^(2*N+1-j)-q^j)*hb

private theorem weight_step (q : ℝ) (N i : ℕ) :
    oddWeight q N (i+1) = oddWeight q N i *
      (base q * (1-grid q N*base q^i) * (1-grid q N/q*base q^i) /
      ((1-base q*base q^i)*(1-1/q^3*base q^i))) := by
  simp only [oddWeight, poch_succ, pow_succ (base q), div_mul_div_comm]
  congr 1 <;> ring

private theorem ratio {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ x) (a : ℝ) :
    ((q^2)⁻¹*(1-a*x⁻¹)*(1-a/q*x⁻¹)/((1-(q^2)⁻¹*x⁻¹)*(1-1/q^3*x⁻¹))) *
    ((q*(x*q^2)-1)*(x*q^2-1)) = q^2*(a-x)*(a-q*x) := by
  have hq0 := zero_lt_one.trans hq
  have hx0 := zero_lt_one.trans_le hx
  have ha : 0 < 1-(q^2)⁻¹*x⁻¹ :=
    sub_pos.mpr ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)).trans_lt
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by decide))))
  have hb : 0 < 1-1/q^3*x⁻¹ :=
    sub_pos.mpr ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)).trans_lt
      (div_lt_self zero_lt_one (one_lt_pow₀ hq (by decide))))
  rw [div_mul_eq_mul_div, div_eq_iff (mul_pos ha hb).ne']
  field_simp
  ring

theorem balance {q : ℝ} (hq : 1 < q) (N i : ℕ) :
    oddWeight q N (i+1) * down q (i+1) = oddWeight q N i * up q N i := by
  rw [weight_step, mul_assoc]
  apply congrArg (fun x => oddWeight q N i * x)
  unfold base down up
  rw [inv_pow, Nat.mul_add, Nat.mul_one, pow_add]
  simpa only [grid, ← pow_mul] using
    ratio hq (one_le_pow₀ hq.le (n := 2*i)) (q^(2*N))

theorem transpose {q : ℝ} (hq : 1 < q) (N : ℕ) (f g : ℕ → ℝ) :
    (∑ i : Fin (N+1), oddWeight q N i * act q N f i * g i) =
      ∑ i : Fin (N+1), oddWeight q N i * f i * act q N g i := by
  let flux (i : ℕ) :=
    oddWeight q N i * down q i * (f i * g (i-1) - f (i-1) * g i)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  trans ∑ i : Fin (N+1), (flux (i.val+1) - flux i)
  · apply sum_congr rfl
    intro i _
    simp only [flux, act, Nat.add_sub_cancel, balance hq]
    ring
  · rw [Fin.sum_univ_eq_sum_range (fun i => flux (i+1) - flux i), sum_range_sub]
    simp only [flux, balance hq]
    simp [down, up]

private theorem edge_next {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    edge q (u/q) N (i+1) = (u-q*q^(2*i))/(q^(2*N)-q*q^(2*i)) * edge q (u/q) N i := by
  have hq0 := (zero_lt_one.trans hq).ne'
  unfold edge
  rw [poch_succ, poch_succ, mul_div_mul_comm, mul_comm]
  congr 1
  simp only [base, grid, inv_pow, ← pow_mul]
  field_simp
  rw [← neg_sub, ← neg_sub _ (q^(2*N)), neg_div, div_neg]

private theorem shifted_next {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    edge q (q^2*u/q) N (i+1) =
      q*q^(2*i)*(q*u-1)/(q^(2*N)-q*q^(2*i)) * edge q (u/q) N i := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hp : poch (base q) (q^2*u/q) (i+1) = poch (base q) (u/q) i * (1-q*u) := by
    rw [poch_succ, mul_comm, Kernel.poch_shift,
      show q^2*u/q*base q = u/q by unfold base; field_simp,
      show q^2*u/q = q*u by field_simp, mul_comm]
  unfold edge
  rw [hp, poch_succ, mul_div_mul_comm, mul_comm]
  congr 1
  simp only [base, grid, inv_pow, ← pow_mul]
  field_simp
  rw [← neg_sub, ← neg_sub _ (q^(2*N)), neg_div, div_neg]

private theorem edge_up {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    up q N i * edge q (u/q) N (i+1) =
      q^2*(q^(2*N)-q^(2*i))*(u-q*q^(2*i)) * edge q (u/q) N i := by
  rw [edge_next hq]
  unfold up
  have h := sub_ne_zero.mpr (odd_gap hq N i)
  field_simp

private theorem scalar (q a x u t : ℝ) (ha : a ≠ 0) (hx : a ≠ q*x) :
    let y := x*q^2
    let w := (u-q*x)/(a-q*x)*t
    (1-q^2*u)*(1-u/a)*(q*x*(q*u-1)/(a-q*x)*t) =
      (1-q*u)^2*w - u/a*((q*y-1)*(y-1)*t +
        ((q*y-1)*(q*a-y)+(q*a-q*y)*(q^2*y-1))*w +
          q^2*(a-y)*(u-q*y)*w) := by
  dsimp only
  have h := sub_ne_zero.mpr hx
  field_simp
  ring

private theorem edge_translate {q : ℝ} (hq : 1 < q) (u : ℝ) (N i : ℕ) :
    (1-q^2*u)*(1-u/q^(2*N))*edge q (q^2*u/q) N i =
      (1-q*u)^2*edge q (u/q) N i - u/q^(2*N)*act q N (edge q (u/q) N) i := by
  have hq0 := (zero_lt_one.trans hq).ne'
  unfold act
  rw [edge_up hq]
  unfold down mid
  cases i with
  | zero =>
    simp [edge]
    field_simp
    ring
  | succ i =>
    simp only [Nat.add_sub_cancel, shifted_next hq, edge_next hq,
      Nat.mul_add, Nat.mul_one, pow_add]
    exact scalar q (q^(2*N)) (q^(2*i)) u (edge q (u/q) N i)
      (pow_ne_zero _ hq0) (odd_gap hq N i)

def row (q u : ℝ) (N j : ℕ) : ℝ :=
  ∑ i : Fin (N+1), oddWeight q N i * edge q (u/q) N i * column q N j i

/-- The first row at a real parameter satisfies the same shift as the signed spectral product. -/
theorem row_shift {q : ℝ} (hq : 1 < q) (u : ℝ) {N j : ℕ} (hj : j ≤ 2*N+1) :
    (1-q^2*u)*(1-u/q^(2*N))*row q (q^2*u) N j =
      ((1-q*u)^2-q*u/q^(2*N+1)*(q^(2*N+1-j)-q^j)^2)*row q u N j := by
  have hx : q*u/q^(2*N+1) = u/q^(2*N) := by
    rw [pow_succ', mul_div_mul_left _ _ (zero_lt_one.trans hq).ne']
  rw [hx, sub_mul _ _ (row q u N j)]
  let f := edge q (u/q) N
  let g := column q N j
  trans (1-q*u)^2*row q u N j - u/q^(2*N)*
    (∑ i : Fin (N+1), oddWeight q N i * act q N f i * g i)
  · unfold row
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [f, g]
    linear_combination (oddWeight q N i * column q N j i) * edge_translate hq u N i
  · rw [transpose hq]
    congr 1
    unfold row
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [f, g]
    rw [twice hq hj (Nat.le_of_lt_succ i.isLt)]
    ring

theorem row_at_q {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2*N+1) :
    row q q N j = (q^(2*N+1-j)-q^j)/(q^(2*N+1)-1) * P q (2*N+1) 0 j := by
  have hq0 := (zero_lt_one.trans hq).ne'
  unfold row
  rw [sum_eq_single 0]
  · simp [column, div_self hq0, edge]
    have h := P_diff hq (show 0 ≤ 2*N+1 by omega) hj
    simp at h
    rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr
      (one_lt_pow₀ hq (Nat.succ_ne_zero _)).ne'), mul_comm]
    exact h
  · intro i _ hi
    have hn : i.val ≠ 0 := fun he => hi (Fin.ext he)
    simp [div_self hq0, edge_one, hn]
  · simp

end OddRow
end RamifiedSiegelSeries

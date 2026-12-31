module

public import RamifiedSiegelSeries.AtInfinityEntries

/-!
# The column recursion of the row-space matrix

Reverse the output index of H. A column becomes the weights of walks from
zero on the nonnegative integers, with up weight q^(-a-1) and down weight
1-q^(-a) from height a. The two contributions to each endpoint telescope
after multiplication by q^(r+1)-1.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FourierExpansion
open AtInfinity Finset

variable {q : ℝ} {m n r t : ℕ}

def tri (r : ℕ) : ℕ := r * (r + 1) / 2

private theorem tri_step (r : ℕ) : tri (r+1) = tri r + (r+1) := by
  unfold tri
  rw [show (r+1)*(r+1+1) = r*(r+1) + 2*(r+1) by ring, Nat.add_mul_div_left _ _ (by decide)]

private theorem gap (hq : 1 < q) (r : ℕ) : (q:ℂ)^(r+1)-1 ≠ 0 := by
  rw [sub_ne_zero, ← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
  exact (one_lt_pow₀ hq (Nat.succ_ne_zero r)).ne'

private theorem even_ne (hq : 1 < q) (r : ℕ) : fac ((q:ℂ)^2) r ≠ 0 := by
  rw [← Complex.ofReal_pow]
  exact fac_ne (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)) r

private theorem fac_step (q : ℂ) (r : ℕ) :
    fac q (r+1) = fac q r * (q^(r+1)-1) := prod_range_succ _ _

private theorem fac_split (q : ℂ) (r : ℕ) :
    fac q (2*r) = fac (q^2) r * ∏ k ∈ range r, (q^(2*k+1)-1) := by
  induction r with
  | zero => simp [fac]
  | succ r ih =>
    rw [Nat.mul_succ, fac_step q (2*r+1), fac_step q (2*r), ih, fac_step (q^2),
      prod_range_succ, ← pow_mul, Nat.mul_succ]
    ring

/-- Weight of walks of length r ending at height t. -/
def walks (q : ℂ) (r t : ℕ) : ℂ :=
  if t ≤ r ∧ r%2 = t%2 then
    let k := (r-t)/2
    q^(k^2) * fac q r / (q^(tri r) * fac q t * fac (q^2) k)
  else 0

theorem walks_zero (h : r < t) : walks (q:ℂ) r t = 0 := by simp [walks, h.not_ge]

theorem H_walks (hq : 1 < q) (r j : Fin (n+1)) :
    H q n j r = walks q r.val (n-j.val) := by
  by_cases h : n-j.val ≤ r.val ∧ r.val%2 = (n-j.val)%2
  · let k := (r.val-(n-j.val))/2
    have hk : j.val = n-r.val + 2*k := by unfold k; omega
    have hl : 2*k ≤ r.val := by omega
    have ht : n-j.val = r.val-2*k := by omega
    have hf := fac_ne hq (2*k)
    rw [fac_split] at hf
    have ho := right_ne_zero_of_mul hf
    have he := left_ne_zero_of_mul hf
    have hn := Full.nz hq
    have hr := fac_ne hq (r.val-2*k)
    rw [H_entry hq r j hk, gaussian, ite_eq_left hl, fac_split, walks, ite_eq_left h]
    change _ = (q:ℂ)^(k^2) * _ / ((q:ℂ)^(tri r.val) * fac q (n-j.val) * fac ((q:ℂ)^2) k)
    rw [ht, tri]
    field_simp
  · rw [H_zero hq r j (by rintro ⟨k, hk⟩; omega), walks, ite_eq_right h]

private theorem up (hq : 1 < q) (r t : ℕ) :
    ((q:ℂ)^(r+1)-1) * (walks q r t / (q:ℂ)^(t+1)) =
      ((q:ℂ)^(r+1) - (q:ℂ)^(r+1)/(q:ℂ)^(t+1)) * walks q (r+1) (t+1) := by
  by_cases h : t ≤ r ∧ r%2 = t%2
  · have ht := gap hq t
    have hf := fac_ne hq t
    have he := even_ne hq ((r-t)/2)
    have hn := Full.nz hq
    simp only [walks, ite_eq_left h, ite_eq_left (show t+1 ≤ r+1 ∧ (r+1)%2 = (t+1)%2 by omega),
      Nat.add_sub_add_right, tri_step, fac_step, pow_add (q:ℂ) (tri r)]
    field_simp
  · simp only [walks, ite_eq_right h, ite_eq_right (show ¬(t+1 ≤ r+1 ∧ (r+1)%2 = (t+1)%2)
      by omega), zero_div, mul_zero]

private theorem down (hq : 1 < q) (r t : ℕ) :
    ((q:ℂ)^(r+1)-1) * (walks q r (t+1) * (1 - 1/(q:ℂ)^(t+1))) =
      ((q:ℂ)^(r+1)/(q:ℂ)^t - 1) * walks q (r+1) t := by
  by_cases h : t+1 ≤ r ∧ r%2 = (t+1)%2
  · let k := (r-(t+1))/2
    have hx : r+1 = t + 2*(k+1) := by unfold k; omega
    have hp : (q:ℂ)^(r+1)/(q:ℂ)^t = ((q:ℂ)^2)^(k+1) := by
      rw [hx, pow_add, pow_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (Full.nz hq))]
    have hq' := one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)
    have hg : ((q:ℂ)^2)^(k+1)-1 ≠ 0 := by rw [← Complex.ofReal_pow]; exact gap hq' k
    have ht := gap hq t
    have hf := fac_ne hq t
    have he := even_ne hq k
    have hn := Full.nz hq
    rw [hp]
    simp only [walks, ite_eq_left h, ite_eq_left (show t ≤ r+1 ∧ (r+1)%2 = t%2 by omega),
      show (r+1-t)/2 = k+1 by omega, show (r-(t+1))/2 = k from rfl,
      tri_step, fac_step, pow_add (q:ℂ) (tri r), show (k+1)^2 = k^2 + (2*k+1) by ring,
      pow_add (q:ℂ) (k^2)]
    have hr : (q:ℂ)^(r+1) = (q:ℂ)^(t+1) * (q:ℂ)^(2*k+1) := by
      rw [← pow_add, show t+1+(2*k+1) = r+1 by omega]
    rw [hr]
    field_simp
  · by_cases he : t = r+1
    · subst t
      rw [div_self (pow_ne_zero _ (Full.nz hq)), sub_self, zero_mul, walks_zero (by omega)]
      ring
    · simp only [walks, ite_eq_right h, ite_eq_right (show ¬(t ≤ r+1 ∧ (r+1)%2 = t%2)
        by omega), zero_mul, mul_zero]


theorem walks_step (hq : 1 < q) (r t : ℕ) :
    walks q (r+1) t =
      (if t = 0 then 0 else walks q r (t-1) / (q:ℂ)^t) +
      walks q r (t+1) * (1 - 1/(q:ℂ)^(t+1)) := by
  apply mul_left_cancel₀ (gap hq r)
  rw [mul_add, down hq]
  cases t with
  | zero => simp
  | succ t =>
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, up hq]
    ring

private theorem roll_up (q : ℝ) (r : ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ range (r+2), (if t = 0 then 0 else walks q r (t-1) / (q:ℂ)^t) * f t) =
    ∑ t ∈ range (r+1), walks q r t * (f (t+1) / (q:ℂ)^(t+1)) := by
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul, add_zero]
  apply sum_congr rfl
  intro t _
  ring

private theorem roll_down (q : ℝ) (r : ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ range (r+2), walks q r (t+1) * (1 - 1/(q:ℂ)^(t+1)) * f t) =
    ∑ t ∈ range (r+1), walks q r t * ((1 - 1/(q:ℂ)^t) * f (t-1)) := by
  conv_rhs => rw [sum_range_succ']
  rw [sum_range_succ, sum_range_succ]
  simp [walks_zero (q := q) (r := r) (t := r+1) (by omega),
    walks_zero (q := q) (r := r) (t := r+1+1) (by omega), mul_assoc]

/-- Apply one more walk step to an arbitrary test function. -/
theorem walks_sum (hq : 1 < q) (r : ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ range (r+2), walks q (r+1) t * f t) =
    ∑ t ∈ range (r+1), walks q r t *
      (f (t+1)/(q:ℂ)^(t+1) + (1 - 1/(q:ℂ)^t)*f (t-1)) := by
  simp only [walks_step hq r, add_mul, mul_add, sum_add_distrib]
  rw [roll_up, roll_down]

/-- Forward evolution of a family known only inside r+a ≤ n. -/
theorem walks_expansion (hq : 1 < q) (D : ℕ → ℕ → ℂ)
    (hD : ∀ r a, r+a < n →
      D (r+1) a = D r (a+1)/(q:ℂ)^(a+1) + (1 - 1/(q:ℂ)^a) * D r (a-1))
    (r k : ℕ) (h : r+k ≤ n) :
    D (r+k) 0 = ∑ t ∈ range (r+1), walks q r t * D k t := by
  induction r generalizing k with
  | zero => simp [walks, tri, fac]
  | succ r ih =>
    rw [Nat.succ_add, ← Nat.add_succ, ih (k+1) (by omega), walks_sum hq]
    apply sum_congr rfl
    intro t ht
    rw [hD k t (by have := mem_range.mp ht; omega)]

end RamifiedSiegelSeries.FourierExpansion

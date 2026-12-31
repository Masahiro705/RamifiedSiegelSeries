module

public import RamifiedSiegelSeries.ValencyDefinition

/-!
# Terminating basic hypergeometric series for the valency sum

The products here are products of consecutive term ratios, so the empty
product is the first normalized term. Only the finite range of nonzero terms
is used. In particular, the change of origin for M < s avoids dividing by
a vanishing initial term.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Finset AtInfinity

/-- Summand of (11.4), after removing the common power and Gaussian factor. -/
def term (q : ℂ) (A M s t : ℕ) : ℂ :=
  q^((A-t)*(s-t)) * gaussian q A t * D q M (s-t)

/-- Consecutive term ratio of the terminating ₃φ₂ with upper parameters
q^(-(A-b)), q^(-(s-b)), 0, and argument q. For b = s-M and c = M-s
(natural subtraction), the two lower parameters are q^(b+c+1), -q^(c+1). -/
def ratio32 (q : ℂ) (A M s h : ℕ) : ℂ :=
  let b := s-M
  let c := M-s
  q * (1 - (q^(A-b))⁻¹*q^h) * (1 - (q^(s-b))⁻¹*q^h) /
    ((1-q^(h+1)) * (1-q^(b+c+1)*q^h) * (1-(-q^(c+1))*q^h))

/-- The ₃φ₂ in either (12.1) or (12.2), starting at b = s-M. -/
def phi32 (q : ℂ) (A M s : ℕ) : ℂ :=
  ∑ h ∈ range (min A s - (s-M) + 1), ∏ j ∈ range h, ratio32 q A M s j

variable {q : ℝ} {A M s t h : ℕ}

private theorem gap (hq : 1 < q) {k : ℕ} (hk : 0 < k) : (q:ℂ)^k - 1 ≠ 0 := by
  rw [sub_ne_zero, ← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
  exact (one_lt_pow₀ hq hk.ne').ne'

private theorem fac_next (q : ℂ) (d : ℕ) : fac q (d+1) = fac q d * (q^(d+1)-1) :=
  prod_range_succ _ _

private theorem gaussian_next (hq : 1 < q) (ht : t < A) :
    gaussian q A (t+1) * ((q:ℂ)^(t+1)-1) = gaussian q A t * ((q:ℂ)^(A-t)-1) := by
  rw [gaussian,gaussian,ite_eq_left (show t+1 ≤ A from ht),ite_eq_left ht.le,show A-t = A-(t+1)+1 by omega]
  have h1 := fac_ne hq (t+1)
  have h2 := fac_ne hq t
  have h3 := fac_ne hq (A-(t+1))
  have h4 := fac_ne hq (A-(t+1)+1)
  field_simp
  rw [fac_next _ t,fac_next _ (A-(t+1))]
  ring

private theorem D_next (hq : 1 < q) (M d : ℕ) :
    D q M (d+1) * ((q:ℂ)^(d+1)-1) = D q M d * ((q:ℂ)^(2*(M-d))-1) := by
  rw [D,D,prod_range_succ]
  have h1 := fac_ne hq (d+1)
  have h2 := fac_ne hq d
  field_simp
  rw [fac_next]
  ring

/-- Cleared form of the ratio, usable in either direction. -/
private theorem term_balance (hq : 1 < q) (M : ℕ) (ht : t < A) (hs : t < s) :
    term q A M s (t+1) * (((q:ℂ)^(t+1)-1) * ((q:ℂ)^(2*(M-(s-(t+1))))-1)) *
        ((q:ℂ)^(A-t) * (q:ℂ)^(s-t)) =
      term q A M s t * q * (((q:ℂ)^(A-t)-1) * ((q:ℂ)^(s-t)-1)) := by
  have hp : (q:ℂ)^((A-(t+1))*(s-(t+1))) * ((q:ℂ)^(A-t) * (q:ℂ)^(s-t)) =
      (q:ℂ)^((A-t)*(s-t)) * q := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    congr 1
    rw [show A-t=A-(t+1)+1 by omega, show s-t=s-(t+1)+1 by omega]
    ring
  have hd := D_next hq M (s-(t+1))
  rw [show s-(t+1)+1 = s-t by omega] at hd
  unfold term
  calc
    _ = ((q:ℂ)^((A-(t+1))*(s-(t+1))) * ((q:ℂ)^(A-t) * (q:ℂ)^(s-t))) *
        (gaussian q A (t+1) * ((q:ℂ)^(t+1)-1)) *
        (D q M (s-(t+1)) * ((q:ℂ)^(2*(M-(s-(t+1))))-1)) := by ring
    _ = _ := by rw [hp, gaussian_next hq ht, ← hd]; ring

private theorem shifted_inverse {q : ℂ} (hq : q ≠ 0) {a h : ℕ} (ha : h ≤ a) :
    (q^a)⁻¹ * q^h = (q^(a-h))⁻¹ := by
  apply mul_left_cancel₀ (pow_ne_zero (a-h) hq)
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel ha, inv_mul_cancel₀ (pow_ne_zero _ hq),
    mul_inv_cancel₀ (pow_ne_zero _ hq)]

private theorem lower32 (q : ℂ) (s M h : ℕ) (hh : s-M+h < s) :
    (1-q^(h+1)) * (1-q^(s-M+(M-s)+1)*q^h) * (1-(-q^(M-s+1))*q^h) =
      (q^(s-M+h+1)-1) * (q^(2*(M-(s-(s-M+h+1))))-1) := by
  rw [neg_mul, ← pow_add, ← pow_add,
    show M-(s-(s-M+h+1)) = M-s+1+h by omega, Nat.mul_comm 2, pow_mul]
  rcases le_total s M with hs | hs
  · rw [Nat.sub_eq_zero_of_le hs,zero_add,zero_add]
    ring
  · rw [Nat.sub_eq_zero_of_le hs, add_zero,zero_add,Nat.add_comm 1 h,
      show s-M+1+h = s-M+h+1 by omega]
    ring

private theorem forward_alg {x y Q B C L : ℂ} (hb : B ≠ 0) (hc : C ≠ 0) (hl : L ≠ 0)
    (he : y * L * (B*C) = x * Q * ((B-1)*(C-1))) :
    y = x * (Q * (1-B⁻¹) * (1-C⁻¹) / L) := by
  field_simp
  linear_combination he

theorem term_forward (hq : 1 < q) (hA : s-M+h < A) (hs : s-M+h < s) :
    term q A M s (s-M+h+1) = term q A M s (s-M+h) * ratio32 q A M s h := by
  have h0 := Full.nz hq
  unfold ratio32
  dsimp only
  rw [shifted_inverse h0 (by omega : h ≤ A-(s-M)),
    shifted_inverse h0 (by omega : h ≤ s-(s-M)), Nat.sub_sub, Nat.sub_sub s,
    lower32 q s M h hs]
  exact forward_alg (pow_ne_zero _ h0) (pow_ne_zero _ h0)
    (mul_ne_zero (gap hq (by omega)) (gap hq (by omega))) (term_balance hq M hA hs)

private theorem product_shift (T R : ℕ → ℂ) {m : ℕ}
    (hstep : ∀ h < m, T (h+1) = T h * R h) (h : ℕ) (hh : h ≤ m) :
    T h = T 0 * ∏ j ∈ range h, R j := by
  induction h with
  | zero => simp
  | succ h ih => rw [hstep h hh, ih (by omega),prod_range_succ,mul_assoc]

/-- Equations (12.1) and (12.2) with the common factor removed. -/
theorem valency_series (hq : 1 < q) {A M s : ℕ} (hs : s ≤ A+M) :
    (∑ t ∈ Icc (s-M) (min A s), term q A M s t) = term q A M s (s-M) * phi32 q A M s := by
  rw [phi32,mul_sum]
  symm
  refine sum_bij' (fun h _ ↦ s-M+h) (fun t _ ↦ t-(s-M)) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Icc]; intro; omega
  · simp only [mem_range, mem_Icc]; intro; omega
  · intro h _; omega
  · simp only [mem_Icc]; intro; omega
  · intro h hh
    rw [mem_range] at hh
    symm
    simpa only [Nat.add_zero] using
      product_shift (fun j ↦ term q A M s (s-M+j)) (ratio32 q A M s)
        (m := min A s-(s-M)) (fun j hj ↦ term_forward hq (by omega) (by omega)) h (by omega)

/-- Consecutive term ratio of the ₃φ₁ with upper parameters q^(-s),
q^(-M), -q^(-M), lower parameter q^(A-s+1), and argument -q^(2M+A+1).
Here the argument and the ₃φ₁ correction contribute q^(2M+A+1)/q^h. -/
def ratio31 (q : ℂ) (A M s h : ℕ) : ℂ :=
  q^(2*M+A+1) / q^h * (1-(q^s)⁻¹*q^h) * (1-(q^M)⁻¹*q^h) *
    (1-(-(q^M)⁻¹)*q^h) / ((1-q^(h+1)) * (1-q^(A-s+1)*q^h))

/-- Expansion from the last nonzero term, as in (12.3). -/
def phi31 (q : ℂ) (A M s : ℕ) : ℂ :=
  ∑ h ∈ range (min s M + 1), ∏ j ∈ range h, ratio31 q A M s j

private theorem reverse_alg {x y Q B C P R : ℂ} (hq : Q ≠ 0) (hp : P ≠ 0)
    (hr : R ≠ 0) (hb : B-1 ≠ 0) (hc : C-1 ≠ 0)
    (he : y * ((P-1)*(R-1)) * (B*C) = x * Q * ((B-1)*(C-1))) :
    x = y * (P*R*(B*C) / Q * (1-P⁻¹) * (1-R⁻¹) / ((1-C)*(1-B))) := by
  rw [show (1-C)*(1-B) = (B-1)*(C-1) by ring]
  field_simp
  linear_combination -he

theorem term_reverse (hq : 1 < q) (hs : s ≤ A) (hl : h < s) (hm : h < M) :
    term q A M s (s-(h+1)) = term q A M s (s-h) * ratio31 q A M s h := by
  let t := s-(h+1)
  have ht : t < s := by dsimp [t]; omega
  have h0 := Full.nz hq
  have he := term_balance hq M (ht.trans_le hs) ht
  have hs' : s-(t+1) = h := by dsimp [t]; omega
  have ht' : s-h = t+1 := by dsimp [t]; omega
  have hd : s-t = h+1 := by dsimp [t]; omega
  have ha : A-s+1+h = A-t := by dsimp [t]; omega
  have hv : (q:ℂ)^(2*M+A+1) / (q:ℂ)^h =
      (q:ℂ)^(t+1) * (q:ℂ)^(2*(M-h)) * ((q:ℂ)^(A-t)*(q:ℂ)^(s-t)) / (q:ℂ) := by
    rw [div_eq_div_iff (pow_ne_zero _ h0) h0, ← pow_succ, ← pow_add, ← pow_add, ← pow_add,
      ← pow_add]
    congr 1
    omega
  have hv' : (1-((q:ℂ)^(M-h))⁻¹) * (1+((q:ℂ)^(M-h))⁻¹) =
      1-((q:ℂ)^(2*(M-h)))⁻¹ := by
    rw [Nat.mul_comm 2, pow_mul, ← inv_pow]
    ring
  rw [hs'] at he
  rw [ratio31, neg_mul, sub_neg_eq_add, shifted_inverse h0 hl.le, shifted_inverse h0 hm.le,
    ← pow_add, ha, mul_assoc _ (1-((q:ℂ)^(M-h))⁻¹), hv', ht', ← hd, Nat.sub_sub_self ht.le, hv]
  exact reverse_alg h0 (pow_ne_zero _ h0) (pow_ne_zero _ h0)
    (gap hq (by omega)) (gap hq (by omega)) he

/-- Formula (12.3) with the common factor removed. -/
theorem valency_series_reverse (hq : 1 < q) {A M s : ℕ} (hs : s ≤ A) :
    (∑ t ∈ Icc (s-M) (min A s), term q A M s t) = gaussian q A s * phi31 q A M s := by
  have hstart : term q A M s s = gaussian q A s := by simp [term,D,fac]
  rw [phi31,mul_sum]
  symm
  refine sum_bij' (fun h _ ↦ s-h) (fun t _ ↦ s-t) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Icc]; intro; omega
  · simp only [mem_range, mem_Icc]; intro; omega
  · simp only [mem_range]; intro; omega
  · simp only [mem_Icc]; intro; omega
  · intro h hh
    rw [mem_range] at hh
    symm
    simpa only [Nat.sub_zero,hstart] using
      product_shift (fun j ↦ term q A M s (s-j)) (ratio31 q A M s)
        (m := min s M) (fun j hj ↦ term_reverse hq hs (by omega) (by omega)) h (by omega)

end RamifiedSiegelSeries.FiniteFourier

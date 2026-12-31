module

public import RamifiedSiegelSeries.ValencyDefinition

/-! # The three predecessor terms of the plane-counting recurrence

Separate the power of q from the two Gaussian factors. The latter form
a multinomial, symmetric in the pairing rank and intersection dimension.
The third index contributes the count D of isotropic planes.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Finset AtInfinity

variable {q : ℝ} {m i k t l j : ℕ}

private def exponent (m i k t l : ℕ) : ℕ :=
  k*(2*m-i-t-l)-(∑ a ∈ range k, a)+(i-k-t)*l

private theorem exponent_full (hi : i ≤ m) (hk : k+t ≤ i) (hl : l ≤ m-i) :
    exponent m i k t l + (∑ a ∈ range k, a) = k*(2*m-i-t-l) + (i-k-t)*l := by
  have h : (∑ a ∈ range k, a) ≤ k*(2*m-i-t-l) := by
    calc
      _ ≤ ∑ _ ∈ range k, (2*m-i-t-l) := sum_le_sum fun a ha ↦ by
        have := mem_range.mp ha
        omega
      _ = _ := by simp
  unfold exponent
  omega

private def multi (q : ℂ) (i k t : ℕ) : ℂ :=
  fac q i / (fac q k * fac q t * fac q (i-k-t))

private theorem valency_eq (hq : 1 < q) (hk : k+t ≤ i) (m l : ℕ) :
    valency q m i k t l =
      (q:ℂ)^exponent m i k t l * (multi q i k t * D q (m-i) l) := by
  have h : gaussian q i k * gaussian q (i-k) t = multi q i k t := by
    rw [gaussian, ite_eq_left (by omega : k ≤ i), gaussian,
      ite_eq_left (by omega : t ≤ i-k), multi]
    have h₁ := fac_ne hq k
    have h₂ := fac_ne hq t
    have h₃ := fac_ne hq (i-k-t)
    have h₄ := fac_ne hq (i-k)
    field_simp
  rw [valency, ← h, exponent]
  ring

private theorem fac_step (q : ℂ) (k : ℕ) : fac q (k+1) = fac q k * (q^(k+1)-1) :=
  prod_range_succ _ _

private theorem multi_step (hq : 1 < q) (hk : k+1+t ≤ i) :
    multi q i k t * ((q:ℂ)^(i-k-t)-1) =
      multi q i (k+1) t * ((q:ℂ)^(k+1)-1) := by
  have e : i-k-t = i-(k+1)-t+1 := by omega
  have h₁ := fac_ne hq k
  have h₂ := fac_ne hq t
  have h₃ := fac_ne hq (i-(k+1)-t)
  have h₄ := fac_ne hq (i-(k+1)-t+1)
  have h₅ := fac_ne hq (k+1)
  rw [multi, multi, e]
  field_simp
  rw [fac_step _ k, fac_step _ (i-(k+1)-t)]
  ring

private theorem multi_step' (hq : 1 < q) (hk : k+(t+1) ≤ i) :
    multi q i k t * ((q:ℂ)^(i-k-t)-1) =
      multi q i k (t+1) * ((q:ℂ)^(t+1)-1) := by
  have h (s : ℕ) : multi q i k s = multi q i s k := by
    rw [multi, multi, mul_comm (fac q k), show i-k-s = i-s-k by omega]
  rw [h, h (t+1), show i-k-t = i-t-k by omega]
  exact multi_step hq (by omega)

theorem D_step (hq : 1 < q) (m l : ℕ) :
    D q m l * ((q:ℂ)^(2*(m-l))-1) =
      D q m (l+1) * ((q:ℂ)^(l+1)-1) := by
  have h₁ := fac_ne hq l
  have h₂ := fac_ne hq (l+1)
  rw [D, D, prod_range_succ]
  field_simp
  rw [fac_step _ l]
  ring

private theorem shift (q : ℂ) {A B : ℂ} {a b f h d r s : ℕ}
    (hf : f = h+d) (he : a+h = b+r) (hw : A * (q^d-1) = B * (q^s-1)) :
    q^a * A * (q^f-q^h) = q^b * B * q^r * (q^s-1) := by
  calc
    _ = q^(a+h) * (A * (q^d-1)) := by rw [hf, pow_add, pow_add]; ring
    _ = _ := by rw [he, hw, pow_add]; ring

private theorem pred_k (hq : 1 < q) (hi : i ≤ m) (hk : k+t ≤ i) (hl : l ≤ m-i)
    (hj : j+1 = k+t+l) :
    (if k=0 then 0 else valency q m i (k-1) t l * ((q:ℂ)^(2*m-j)-(q:ℂ)^(2*m-(i+l)))) =
    valency q m i k t l * (q:ℂ)^j * ((q:ℂ)^k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one,
      valency_eq hq (show k+t ≤ i by omega), valency_eq hq hk]
    apply shift _ (d := i-k-t) (by omega)
    · have h₁ := exponent_full hi (show k+t ≤ i by omega) hl
      have h₂ := exponent_full hi hk hl
      rw [sum_range_succ, Nat.succ_mul] at h₂
      rw [show i-k-t = i-(k+1)-t+1 by omega, Nat.succ_mul (i-(k+1)-t) l] at h₁
      omega
    · rw [mul_right_comm, multi_step hq hk, mul_right_comm]

private theorem pred_t (hq : 1 < q) (hi : i ≤ m) (hk : k+t ≤ i) (hl : l ≤ m-i)
    (hj : j+1 = k+t+l) :
    (if t=0 then 0 else valency q m i k (t-1) l * ((q:ℂ)^(i+l)-(q:ℂ)^j)) =
    valency q m i k t l * (q:ℂ)^(j+(k+l)) * ((q:ℂ)^t-1) := by
  cases t with
  | zero => simp
  | succ t =>
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one,
      valency_eq hq (show k+t ≤ i by omega), valency_eq hq hk]
    apply shift _ (d := i-k-t) (by omega)
    · have h₁ := exponent_full hi (show k+t ≤ i by omega) hl
      have h₂ := exponent_full hi hk hl
      rw [show 2*m-i-t-l = 2*m-i-(t+1)-l+1 by omega, Nat.mul_succ,
        show i-k-t = i-k-(t+1)+1 by omega, Nat.succ_mul (i-k-(t+1)) l] at h₁
      omega
    · rw [mul_right_comm, multi_step' hq hk, mul_right_comm]

private theorem pred_l (hq : 1 < q) (hi : i ≤ m) (hk : k+t ≤ i) (hl : l ≤ m-i)
    (hj : j+1 = k+t+l) :
    (if l=0 then 0 else valency q m i k t (l-1) *
      ((q:ℂ)^(2*m-(i+(l-1)))-(q:ℂ)^(i+(l-1)))) =
    valency q m i k t l * (q:ℂ)^(j+k) * ((q:ℂ)^l-1) := by
  cases l with
  | zero => simp
  | succ l =>
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, valency_eq hq hk,
      valency_eq hq hk]
    apply shift _ (d := 2*(m-i-l)) (by omega)
    · have h₁ := exponent_full hi hk (show l ≤ m-i by omega)
      have h₂ := exponent_full hi hk hl
      rw [show 2*m-i-t-l = 2*m-i-t-(l+1)+1 by omega, Nat.mul_succ] at h₁
      rw [Nat.mul_succ (i-k-t) l] at h₂
      omega
    · rw [mul_assoc, D_step hq, mul_assoc]

/-- The product (11.3) solves the recurrence for extending the second
isotropic plane by one dimension. Missing predecessors contribute zero. -/
theorem valency_step (hq : 1 < q) (hi : i ≤ m) (hk : k+t ≤ i) (hl : l ≤ m-i)
    (hj : 0 < k+t+l) :
    let j := k+t+l-1
    valency q m i k t l * ((q:ℂ)^j * ((q:ℂ)^(j+1)-1)) =
      (if k=0 then 0 else valency q m i (k-1) t l * ((q:ℂ)^(2*m-j)-(q:ℂ)^(2*m-(i+l)))) +
      (if t=0 then 0 else valency q m i k (t-1) l * ((q:ℂ)^(i+l)-(q:ℂ)^j)) +
      (if l=0 then 0 else valency q m i k t (l-1) *
        ((q:ℂ)^(2*m-(i+(l-1)))-(q:ℂ)^(i+(l-1)))) := by
  intro j
  have he : j+1 = k+t+l := by unfold j; omega
  rw [pred_k hq hi hk hl he, pred_t hq hi hk hl he, pred_l hq hi hk hl he, he,
    pow_add _ j (k+l), pow_add _ j k, pow_add _ (k+t) l, pow_add _ k t, pow_add _ k l]
  ring

end RamifiedSiegelSeries.FiniteFourier

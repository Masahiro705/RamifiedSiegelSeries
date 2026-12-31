module
public import RamifiedSiegelSeries.FullSeries

/-! # Boundary-safe changes of index in the full terminating kernel -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Full
open Finset

def Regular (q t : ℂ) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → 1 - q*t*(q^2)^k ≠ 0

variable {q : ℝ} {t : ℂ} {n I R k : ℕ}

theorem nz (hq : 1 < q) : (q:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'

theorem gn (hq : 1 < q) (i : ℕ) : g q i ≠ 0 :=
  pow_ne_zero _ (pow_ne_zero _ (nz hq))

theorem bn (hq : 1 < q) : b q ≠ 0 := inv_ne_zero (pow_ne_zero _ (nz hq))

theorem gap (hq : 1 < q) {a c : ℕ} (h : a ≠ c) :
    (q:ℂ)^a ≠ (q:ℂ)^c := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Ne, Complex.ofReal_inj]
  exact (show StrictMono (fun m : ℕ => q^m) from fun _ _ he => pow_lt_pow_right₀ hq he).injective.ne h

theorem gm (q : ℂ) (m : ℕ) : g q m = q^(2*m) := (pow_mul _ _ _).symm

theorem bg (q : ℂ) (k : ℕ) : b q^k = (g q k)⁻¹ := inv_pow _ _

theorem zz (hq : 1 < q) (k : ℕ) : g q k * b q^k = 1 := by
  rw [bg, mul_inv_cancel₀ (gn hq _)]

theorem gap' (hq : 1 < q) {a c : ℕ} (h : a ≠ c) :
    1 - (q:ℂ)^a / (q:ℂ)^c ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  exact gap hq h (by simpa using (eq_div_iff (pow_ne_zero _ (nz hq))).mp he |>.symm)

theorem hxy (hq : 1 < q) (I R k : ℕ) :
    1 - (q:ℂ)*g q I*g q R*b q^k ≠ 0 := by
  rw [bg, ← div_eq_mul_inv, gm, gm, gm, ← pow_succ', ← pow_add]
  exact gap' hq (by omega)

theorem hy' (hq : 1 < q) (R : ℕ) : 1 - (q:ℂ)^2*g q R ≠ 0 := by
  rw [gm, ← pow_add]
  exact sub_ne_zero.mpr (by simpa using gap hq (show 0 ≠ 2 + 2*R by omega))

theorem ps (b z : ℂ) (k : ℕ) :
    cPoch b z (k+1) = cPoch b z k * (1-z*b^k) :=
  Normalization.poch_succ _ _ _

theorem vanish (hq : 1 < q) (hi : I < k) : cPoch (b q) (g q I) k = 0 :=
  prod_eq_zero (mem_range.mpr hi) (by rw [zz hq, sub_self])

theorem tshift (b z : ℂ) (k : ℕ) :
    (1 - z*b^k) * cPoch b z k = (1-z) * cPoch b (z*b) k := by
  rw [mul_comm, ← ps]
  unfold cPoch Normalization.poch
  rw [prod_range_succ']
  simp only [pow_succ', ← mul_assoc]
  ring

theorem pred (hq : 1 < q) (I k : ℕ) :
    (g q I - 1)*cPoch (b q) (g q (I-1)) k =
      -(1-g q I*b q^k)*cPoch (b q) (g q I) k := by
  cases I with
  | zero =>
    cases k with
    | zero => simp [g]
    | succ k => rw [vanish hq (Nat.succ_pos k)]; simp [g]
  | succ I =>
    have h : g q (I+1)*b q = g q I := by
      unfold g b
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (nz hq)), mul_one]
    rw [neg_mul, tshift, h, ← neg_mul, neg_sub, Nat.add_sub_cancel]

theorem succ (hq : 1 < q) (R k : ℕ) :
    (1-(q:ℂ)^2*g q R*b q^k)*cPoch (b q) (g q (R+1)) k =
      (1-(q:ℂ)^2*g q R)*cPoch (b q) (g q R) k := by
  have h := pred hq (R+1) k
  rw [Nat.add_sub_cancel, neg_mul, show g q (R+1) = (q:ℂ)^2*g q R from pow_succ' _ _] at h
  rw [show g q (R+1) = (q:ℂ)^2*g q R from pow_succ' _ _, ← neg_sub ((q:ℂ)^2*g q R) 1, neg_mul, h, neg_neg]

theorem tail (hq : 1 < q) (hr : Regular q t n) (hm : I+R < n) (k : ℕ) :
    (1-(q:ℂ)*g q I*g q R*b q^k)*tailFactor q t (I+R) k =
      (1-q*t*g q I*g q R)*tailFactor q t (I+R+1) k := by
  have h := hr (I+R) hm
  rw [pow_add, ← mul_assoc] at h
  have e : g q (I+R+1)/(q:ℂ) = q*g q I*g q R := by
    unfold g
    rw [pow_succ, pow_add]
    have := nz hq
    field_simp
  have e' : g q (I+R)/(q:ℂ) = q*g q I*g q R*b q := by
    unfold g b
    rw [pow_add]
    have := nz hq
    field_simp
  have h₀ : 1-(q:ℂ)*g q I*g q R ≠ 0 := by simpa using hxy hq I R 0
  have h₁ := hxy hq I R k
  have h₂ : 1-q*t*g q I*g q R ≠ 0 := h
  have h₃ := tshift (b q) (q*g q I*g q R) k
  have h₄ : cPoch (b q) (q*g q I*g q R*b q) k =
      (1-q*g q I*g q R*b q^k) * cPoch (b q) (q*g q I*g q R) k / (1-q*g q I*g q R) := by
    rw [eq_div_iff h₀, mul_comm, h₃]
  unfold tailFactor headFactor
  rw [e, e', h₄, ps, ps, pow_add, ← mul_assoc, ← mul_assoc (q*t)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  rw [show ((q:ℂ)^2)^I = g q I from rfl, show ((q:ℂ)^2)^R = g q R from rfl]
  field_simp
  rw [mul_div_mul_right _ _ (show 1-(q:ℂ)*g q I*g q R*t ≠ 0 by convert h₂ using 2; ring)]

end RamifiedSiegelSeries.Full

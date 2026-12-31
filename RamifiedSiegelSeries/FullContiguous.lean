module
public import RamifiedSiegelSeries.FullTerms
public import RamifiedSiegelSeries.FullAlgebra

/-! # Contiguous terms at neighbouring rows and columns -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Full

variable {q : ℝ} {t : ℂ} {n I R k : ℕ}

theorem vanishL (hq : 1 < q) (hi : I < k) (Q t : ℂ) (R e : ℕ) :
    term q Q t I R e k = 0 := by simp [term, vanish hq hi]

theorem vanishR (hq : 1 < q) (hr : R < k) (Q t : ℂ) (I e : ℕ) :
    term q Q t I R e k = 0 := by simp [term, vanish hq hr]

theorem swap (q Q t : ℂ) (I R e k : ℕ) :
    term q Q t I R e k = term q Q t R I e k := by
  unfold term
  rw [add_comm I R, mul_right_comm _ (cPoch _ (g q I) k)]

theorem Qgap (hq : 1 < q) (hk : 2*k < n) :
    1-(q:ℂ)^n*b q^k ≠ 0 := by
  rw [bg, gm, ← div_eq_mul_inv]
  exact gap' hq hk.ne'

private theorem combine_right {a b c d f m w r u : ℂ} (h : a*c = b*d) (hn : f ≠ 0) :
    a*(m*c/(w*r)*u) = b*f*(m*d/(w*(r*f))*u) := by
  simp only [div_eq_mul_inv, mul_inv]
  rw [show a * (m*c*(w⁻¹*r⁻¹)*u) = m*(a*c)*(w⁻¹*r⁻¹)*u by ring, h]
  field_simp

private theorem combine_center {a b c d f m w r : ℂ} (h : a*c = b*d) (hn : f ≠ 0) :
    a*(m/(w*r)*c) = f*b*(m/(w*(r*f))*d) := by
  rw [mul_left_comm, h]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

private theorem combine_shift {a b c d f w r s : ℂ} (h : a*c = b*d) (h' : f*r = s*w)
    (m l p : ℂ) : a*f*(m*r*l/p*c) = s*b*(m*w*l/p*d) := by
  simp only [div_eq_mul_inv]
  linear_combination (norm := ring) (m*l*p⁻¹)*(f*r*h + b*d*h')

theorem right (hq : 1 < q) (hR : 2*R < n) (t : ℂ) (I k : ℕ) :
    (1-(q:ℂ)^2*g q R*b q^k)*term q ((q:ℂ)^n) t I (R+1) 0 k =
    (1-(q:ℂ)^2*g q R)*(1-(q:ℂ)^n*b q^k)*term q ((q:ℂ)^n) t I R 1 k := by
  by_cases h : 2*k < n
  · have hn := Qgap hq h
    unfold term
    rw [Nat.add_zero, Nat.add_zero, ← add_assoc, ps _ ((q:ℂ)^n)]
    exact combine_right (succ hq R k) hn
  · rw [vanishR hq (show R < k by omega), mul_zero]
    by_cases hh : R+1 < k
    · rw [vanishR hq hh, mul_zero]
    rw [show (q:ℂ)^2*g q R = g q k by rw [show k=R+1 by omega]; exact (pow_succ' _ _).symm,
      zz hq, sub_self, zero_mul]
theorem center (hq : 1 < q) (hR : 2*R < n) (hr : Regular q t n) (hm : I+R < n) (k : ℕ) :
    (1-(q:ℂ)*g q I*g q R*b q^k)*term q ((q:ℂ)^n) t I R 0 k =
    (1-(q:ℂ)^n*b q^k)*(1-q*t*g q I*g q R)*term q ((q:ℂ)^n) t I R 1 k := by
  by_cases h : 2*k < n
  · have hn := Qgap hq h
    unfold term
    rw [Nat.add_zero, Nat.add_zero, ps _ ((q:ℂ)^n)]
    exact combine_center (tail hq hr hm k) hn
  · rw [vanishR hq (show R < k by omega), vanishR hq (show R < k by omega), mul_zero, mul_zero]

theorem left (hq : 1 < q) (hr : Regular q t n) (hm : I+R < n) (k : ℕ) :
    (1-(q:ℂ)*g q I*g q R*b q^k)*(g q I-1)*term q ((q:ℂ)^n) t (I-1) R 1 k =
    -(1-g q I*b q^k)*(1-q*t*g q I*g q R)*term q ((q:ℂ)^n) t I R 1 k := by
  by_cases hi : I=0
  · subst I
    cases k with
    | zero => simp [g]
    | succ k => rw [vanishL hq (Nat.succ_pos k)]; simp
  unfold term
  rw [show I-1+R+1 = I+R by omega]
  exact combine_shift (tail hq hr hm k) (pred hq I k) _ _ _

end RamifiedSiegelSeries.Full

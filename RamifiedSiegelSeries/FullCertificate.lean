module
public import RamifiedSiegelSeries.FullContiguous

/-! # Summation certificate for both parities

The certificate is built from the even kernel at the next reverse column.
In the forward step the two new denominator factors cancel; the factor
depending on Q at index k is retained in the adjacent odd term.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Full

variable {q : ℝ} {t : ℂ} {n I R k : ℕ}

def cert (q Q t : ℂ) (I R k : ℕ) : ℂ :=
  let z := b q^k
  (1-q*Q*z)*(1-z)*term q Q t I (R+1) 0 k / (z*(1-q^2*g q R))

theorem cert_now (hq : 1 < q) (t : ℂ) (n I R k : ℕ) :
    b q^k*(1-(q:ℂ)^2*g q R)*cert q ((q:ℂ)^n) t I R k =
      (1-(q:ℂ)*(q:ℂ)^n*b q^k)*(1-b q^k)*term q ((q:ℂ)^n) t I (R+1) 0 k :=
  mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (bn hq)) (hy' hq _))

private theorem jump {z u a c d v : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0)
    (p r s m l w X Y Z H T : ℂ) :
    z*v*(a*c*(u*z*(p*r)*(s*m)*(l*w)*(d*X) /
      (Y*c*(Z*a)*H) * (T/v)) / (u*z*d)) =
    r*m*w*(z*p*s*l*X / (Y*Z*H)*T) := by
  calc
    _ = (z*z⁻¹)*(u*u⁻¹)*(a*a⁻¹)*(c*c⁻¹)*(d*d⁻¹)*(v*v⁻¹)*
        (r*m*w*(z*p*s*l*X / (Y*Z*H)*T)) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by simp [hz, hu, ha, hc, hd, hv]

private theorem stepTail (hq : 1 < q) (t : ℂ) (I R k : ℕ) :
    tailFactor q t (I+R+1) (k+1) =
      tailFactor q t (I+R+1) k / (1-(q:ℂ)*g q I*g q R*b q^k) := by
  have h : g q (I+R+1) / (q:ℂ) = (q:ℂ)*g q I*g q R := by
    unfold g
    rw [pow_succ, pow_add]
    have := nz hq
    field_simp
  unfold tailFactor
  rw [ps, h, div_div]

theorem cert_next (hq : 1 < q) (hI : 2*I ≤ n) (t : ℂ) (R k : ℕ) :
    b q^k*(1-(q:ℂ)*g q I*g q R*b q^k)*cert q ((q:ℂ)^n) t I R (k+1) =
      (1-t*((q:ℂ)^n)^2*b q^k)*(1-b q^k/t)*(1-g q I*b q^k)*term q ((q:ℂ)^n) t I R 1 k := by
  unfold cert
  dsimp only
  by_cases hi : k < I
  · have hq0 := nz hq
    have hc : 1 - b q*b q^k ≠ 0 := by
      rw [← pow_succ', bg, gm, ← one_div, ← pow_zero (q:ℂ)]
      exact gap' hq (by omega)
    have ha : 1-(q:ℂ)^n/q*b q^k ≠ 0 := by
      rw [bg, gm, ← div_eq_mul_inv, div_div, ← pow_succ']
      exact gap' hq (by omega)
    have he : (q:ℂ)*(q:ℂ)^n*(b q*b q^k) = (q:ℂ)^n/q*b q^k := by
      rw [← mul_assoc, show (q:ℂ)*(q:ℂ)^n*b q = (q:ℂ)^n/q by unfold b; field_simp]
    have hy : cPoch (b q) (g q (R+1)) (k+1) =
        (1-(q:ℂ)^2*g q R)*cPoch (b q) (g q R) k := by
      rw [ps, mul_comm, ← succ hq, show g q (R+1) = (q:ℂ)^2*g q R from pow_succ' _ _]
    unfold term
    rw [Nat.add_zero, Nat.add_zero, ← add_assoc I R, hy, stepTail hq, pow_succ' (b q) k, he,
      ps _ (t*((q:ℂ)^n)^2), ps _ (1/t), ps _ (g q I), ps _ (b q), ps _ ((q:ℂ)^n/q),
      one_div_mul_eq_div]
    exact jump (pow_ne_zero _ (bn hq)) (bn hq) ha hc (hy' hq R) (hxy hq I R k)
      _ _ _ _ _ _ _ _ _ _ _
  · rw [vanishL hq (show I < k+1 by omega)]
    rcases Nat.eq_or_lt_of_le (le_of_not_gt hi) with h | h
    · subst k
      rw [zz hq]
      simp
    · rw [vanishL hq h]
      simp

end RamifiedSiegelSeries.Full

module

public import RamifiedSiegelSeries.KernelTerms

/-! # Spatial and summation shifts of the balanced series -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Kernel

open Finset

variable {q u : ℝ} {i j N k : ℕ}

private lemma up_scalar {x y w t h l m r s p e H g d f f' v : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : x-w ≠ 0) (hb : h-y ≠ 0)
    (hh : 1-h ≠ 0) (hp : (1-l)*f' = (1-t)*f) :
    (x-w) * (1-l) *
        (p*y⁻¹ * (e*(1-v*x⁻¹)*((1-h)/(1-h*y⁻¹)*r)) /
          (s*(1-w*x⁻¹)*m) * H * (f'*g) / ((1-h)/(1-d)*u)) =
      (t-1) * (1-d) * ((x-v)/(h-y)) * (p * (e*r) / (s*m) * H * (f*g) / u) := by
  have hr : (x-w) * y⁻¹ * (1-v*x⁻¹) * ((1-h)/(1-h*y⁻¹)) * (1-w*x⁻¹)⁻¹ *
      ((1-h)/(1-d))⁻¹ = -(1-d)*((x-v)/(h-y)) := by
    rw [show 1-h*y⁻¹ = -(h-y)/y by field_simp; ring,
      show 1-w*x⁻¹ = (x-w)/x by field_simp, inv_div]
    field_simp
  calc
    _ = ((x-w) * y⁻¹ * (1-v*x⁻¹) * ((1-h)/(1-h*y⁻¹)) * (1-w*x⁻¹)⁻¹ *
          ((1-h)/(1-d))⁻¹) * ((1-l)*f') * (p * (e*r) / (s*m) * H * g / u) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
    _ = _ := by rw [hr, hp]; ring

lemma hyp_up (hq : 1 < q) (hu : Generic q u) (N i j k : ℕ) :
    (grid q i-grid q N/q) * (1-q^2*grid q i*base q^k) * hyp q u N (i+1) j k =
    (q^2*grid q i-1) * (1-q^2*u*grid q i*base q^k) * B q u (grid q i) (grid q j) *
      hyp q u N i j k := by
  have hs := x_shift hq i k
  have hu0 : 1 - q^2*u*grid q i ≠ 0 := by simpa using safe_up hq hu i 0
  unfold hyp B
  rw [u_shift hq hu i j, u_shift hq hu i k, poch_succ, poch_succ, add_mul, one_mul,
    pow_add, base_pow q i, base_pow q j, mul_assoc ((1 - q ^ 2 * u * grid q i) /
      (1 - q ^ 2 * u * grid q i * base q ^ k))]
  exact up_scalar (grid_pos hq i).ne' (grid_pos hq j).ne' (odd_gap hq N i)
    (gap hu i j) hu0 hs

private lemma coeff_aux {b q a z m n s t u : ℝ} (hb : b*q^2 = 1)
    (h₁ : 1-a*z ≠ 0) (h₂ : 1-b*z ≠ 0) :
    C q a (b*z) * (b*z*(m*(1-u*q*a*z))*(n*(1-u*q*z)) / (s*(1-a*z)*(t*(1-b*z)))) =
    F q u a z * (z*m*n/(s*t)) := by
  have hb0 : b ≠ 0 := left_ne_zero_of_mul_eq_one hb
  unfold C F
  rw [show a*q^2*(b*z) = a*z by linear_combination a*z*hb]
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (b*b⁻¹)*((1-a*z)*(1-a*z)⁻¹)*((1-b*z)*(1-b*z)⁻¹)*
        ((1-u*q*a*z)*(1-u*q*z)*z⁻¹*(z*m*n*(s⁻¹*t⁻¹))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hb0, mul_inv_cancel₀ h₁, mul_inv_cancel₀ h₂]; ring

lemma coeff_step (hq : 1 < q) (u : ℝ) (hk : k < N) :
    C q (grid q N) (base q ^ (k+1))*hypCoeff q u N (k+1) =
      F q u (grid q N) (base q^k)*hypCoeff q u N k := by
  have hq0 := (zero_lt_one.trans hq).ne'
  have hb : base q*q^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq0)
  have h₁ : 1-grid q N*base q^k ≠ 0 := by
    rw [base_pow, ← div_eq_mul_inv]
    apply sub_ne_zero.mpr
    intro h
    exact (grid_lt hq hk).ne (by simpa using (eq_div_iff (grid_pos hq k).ne').mp h)
  have h₂ : 1-base q*base q^k ≠ 0 := by
    rw [← pow_succ', base_pow]
    exact sub_ne_zero.mpr (by simpa using
      (show grid q (k+1) ≠ 1 by rw [grid_succ]; exact sub_ne_zero.mp (grid_succ_ne hq k)))
  simp only [hypCoeff, poch_succ, pow_succ' (base q) k]
  exact coeff_aux hb h₁ h₂

private lemma step_aux {c f d d' p x y v w r s m n : ℝ} (he : c*d' = f*d) :
    c * (p*d'*(x*v*(y*w))/(r*m*(s*n))) =
      f * (v/m) * (w/n) * (p*d*(x*y)/(r*s)) := by
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination p*x*y*v*w*r⁻¹*s⁻¹*m⁻¹*n⁻¹*he

lemma hyp_step (hq : 1 < q) (u : ℝ) (i j : ℕ) (hk : k < N) :
    C q (grid q N) (base q ^ (k+1)) * hyp q u N i j (k+1) =
      F q u (grid q N) (base q^k) * R u (grid q i) (base q^k) *
      R u (grid q j) (base q^k) * hyp q u N i j k := by
  simp only [hyp, R, poch_succ]
  exact step_aux (coeff_step hq u hk)

def W (q a x : ℝ) := (x-q)*(x-a*q)/q

private lemma down_aux {x y a z t t' : ℝ} (hq : q ≠ 0)
    (hz : 1-u*(q^2*x)*z ≠ 0) (hx : q^2*u*x-y ≠ 0) (hy : q^2*u*y-q^2*x ≠ 0)
    (h : (x-a/q)*(1-q^2*x*z)*t = (q^2*x-1)*(1-q^2*u*x*z)*B q u x y*t') :
    (q^2*x-1)*(q^2*x/q-1)*t' = W q a (q^2*x) * R u (q^2*x) z * B q u y (q^2*x) * t := by
  have hB : B q u y (q^2*x) * B q u x y * q^2 = 1 := by
    unfold B
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hy hx)]
    ring
  rw [show q^2*u*x = u*(q^2*x) by ring] at h
  unfold W R
  calc
    _ = ((q^2*x-q)/q) * B q u y (q^2*x) * q^2 / (1-u*(q^2*x)*z) *
        ((q^2*x-1)*(1-u*(q^2*x)*z)*B q u x y*t') := by
          rw [div_mul_eq_mul_div, eq_div_iff hz, show (q^2*x-q)/q = q^2*x/q-1 by field_simp]
          linear_combination -(q^2*x-1)*(q^2*x/q-1)*(1-u*(q^2*x)*z)*t' * hB
    _ = _ := by rw [← h]; field_simp

lemma hyp_down (hq : 1 < q) (hu : Generic q u) (N i j k : ℕ) :
    (grid q i - 1)*(grid q i/q - 1)*hyp q u N (i-1) j k =
      W q (grid q N) (grid q i) * R u (grid q i) (base q^k) *
      B q u (grid q j) (grid q i) * hyp q u N i j k := by
  cases i with
  | zero =>
    cases k with
    | zero => simp [grid, R]
    | succ k => simp [hyp_zero (q := q) (u := u) hq N j (Nat.succ_pos k)]
  | succ i =>
    have hz := safe hq hu (i+1) k
    have hy := gap hu j (i+1)
    rw [grid_succ] at hz hy ⊢
    exact down_aux (zero_lt_one.trans hq).ne' hz (gap hu i j) hy (hyp_up hq hu N i j k)

end RamifiedSiegelSeries.Kernel

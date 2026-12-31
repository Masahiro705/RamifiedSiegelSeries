module

public import RamifiedSiegelSeries.OldHyper

/-!
# Column shifts of the asymmetric presentation

The terminating factor indexed by `N - j` can vanish. We keep the
shift in cross-multiplied form, dividing only by the nonvanishing odd
factor for the upward shift and the generic factor for the downward one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old

variable {q u : ℝ} {N i j k : ℕ}

lemma old_gap (hq : 1 < q) (N i j k : ℕ) :
    grid q N * grid q i * base q ^ k - q * grid q j ≠ 0 := by
  have hq0 := (zero_lt_one.trans hq).ne'
  rw [Kernel.base_pow, ← div_eq_mul_inv]
  intro h
  have he := (div_eq_iff (Kernel.grid_pos hq k).ne').mp (sub_eq_zero.mp h)
  apply Kernel.odd_gap hq (N+i) (j+k)
  rw [sub_eq_zero, eq_div_iff hq0]
  simp only [grid, pow_add] at he ⊢
  rw [he]
  ring

private lemma cross_scalar {a x y z A B m n f p p' d d' : ℝ}
    (hq : q ≠ 0) (hy : y ≠ 0) (hgap : a * x * z - q * y ≠ 0)
    (hp : (1 - a/y*z) * p = (1 - a/y) * p')
    (hd : (1 - a*x/q/y*z) * d = (1 - a*x/q/y) * d') :
    (y-a)*(a*x*z-q*y) *
      (A * (m*(1-u*x*y⁻¹)/(n*(1-a*x/q*y⁻¹))) * B * (f*p'/d')) =
    q*(u*x-y)*(y-a*z) * (A * (m/n) * B * (f*p/d)) := by
  have hgap' : 1 - a*x/q/y*z ≠ 0 := by
    intro h
    exact hgap (by
      have hh := (eq_div_iff (mul_ne_zero hq hy)).mp
        (show (1 : ℝ) = a*x*z/(q*y) by rw [sub_eq_zero.mp h]; field_simp)
      exact sub_eq_zero.mpr (by simpa using hh.symm))
  have hinv : (1-a*x/q/y*z) * (1-a*x/q/y)⁻¹ * d'⁻¹ = d⁻¹ := by
    rw [mul_assoc, ← mul_inv, ← hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ hgap', one_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv,
    show y-a = y*(1-a/y) by field_simp,
    show a*x*z-q*y = -(q*y)*(1-a*x/q/y*z) by field_simp; ring,
    show u*x-y = -y*(1-u*x/y) by field_simp; ring,
    show y-a*z = y*(1-a/y*z) by field_simp]
  calc
    _ = -q*y^2*(1-u*x/y) * ((1-a/y)*p') *
        ((1-a*x/q/y*z)*(1-a*x/q/y)⁻¹*d'⁻¹) * (A*(m/n)*B*f) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [hinv, ← hp]
      simp only [div_eq_mul_inv]
      ring

private lemma cross (hq : 1 < q) (u : ℝ) (N i j k : ℕ) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (y-a)*(a*x*z-q*y) * oldHyp q u N i (j+1) k =
      q*(u*x-y)*(y-a*z) * oldHyp q u N i j k := by
  have hs (w : ℝ) : w / grid q (j+1) = w / grid q j * base q := by
    rw [Kernel.grid_succ]
    simp only [base, div_eq_mul_inv, mul_inv]
    ring
  simp only [oldHyp, poch_succ, hs, Kernel.base_pow q j]
  exact cross_scalar (zero_lt_one.trans hq).ne' (Kernel.grid_pos hq j).ne'
    (old_gap hq N i j k) (Kernel.poch_shift _ _ _) (Kernel.poch_shift _ _ _)

lemma right (hq : 1 < q) (_hu : Generic q u) (_hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (_hk : k ≤ N) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    ((a-y)*(a-q*y)) * oldHyp q u N i (j+1) k =
      q*(q*y-a)*(y-a*z)*(u*x-y)/(a*x*z-q*y) * oldHyp q u N i j k := by
  dsimp only
  rw [div_mul_eq_mul_div, eq_div_iff (old_gap hq N i j k)]
  linear_combination (q*grid q j-grid q N) * cross hq u N i j k

lemma left (hq : 1 < q) (hu : Generic q u) (_hu0 : u ≠ 0) (_hi : i < N)
    (_hj : j ≤ N) (_hk : k ≤ N) (hj0 : 0 < j) :
    let a := grid q N
    let x := grid q i
    let y := grid q j
    let z := base q ^ k
    (y-a*q^2*z) * oldHyp q u N i (j-1) k =
      (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * oldHyp q u N i j k := by
  dsimp only
  rw [div_mul_eq_mul_div, eq_div_iff (Kernel.gap hu i j)]
  obtain _ | j := j
  · omega
  rw [Kernel.grid_succ, Nat.succ_sub_one]
  linear_combination -q^3 * cross hq u N i j k

end RamifiedSiegelSeries.Old

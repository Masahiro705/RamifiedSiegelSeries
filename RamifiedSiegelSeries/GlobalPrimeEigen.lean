module

public import RamifiedSiegelSeries.GlobalPrimeMatrix
public import RamifiedSiegelSeries.TrivialReflection

/-!
# The spectral coordinates of the three Hecke translates

The sums of the columns of Gunji's inverse change-of-basis matrix
are exactly the three normalizing gamma factors. This identifies
the orbit matrix times the eigenbasis with a scaled Vandermonde matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Matrix Finset Gunji
variable {P Y Z : ℂ}

theorem sum_C (hp : Good P) (hy : Trivial.Generic P Y 2) (j : Fin (2+1)) :
    ∑ i, Trivial.C P Y 2 i j = Trivial.gamma P Y j.val := by
  have h₀ := sub_ne_zero.mpr (hy.2 0 (by decide))
  have h₁ := sub_ne_zero.mpr (hy.2 1 (by decide))
  have h₂ := sub_ne_zero.mpr (hy.2 2 (by decide))
  have h₃ := sub_ne_zero.mpr (hy.1 3 (by decide) (by decide))
  have h₄ := sub_ne_zero.mpr (hp.2 2 (by decide))
  norm_num at h₀ h₁
  have d (i : Fin (2+1)) : Trivial.C P Y 2 i i = 1 := by
    rw [Trivial.C_even _ hp.1 (r := 0) (by omega)]
    simp [denom,div_self (sub_ne_zero.mpr (hy.2 i.val i.isLt.le))]
  rw [Fin.sum_univ_three]
  fin_cases j
  · change Trivial.C P Y 2 0 0 + Trivial.C P Y 2 1 0 + Trivial.C P Y 2 2 0 = _
    rw [d,Trivial.C_upper P Y _ _ (by decide),Trivial.C_upper P Y _ _ (by decide)]
    norm_num [Trivial.gamma,gamma,div_self h₀]
  · change Trivial.C P Y 2 0 1 + Trivial.C P Y 2 1 1 + Trivial.C P Y 2 2 1 = _
    rw [d,Trivial.C_odd _ hp.1 (r := 0) rfl,Trivial.C_upper P Y _ _ (by decide)]
    norm_num [Trivial.gamma,gamma,denom,show Ioc (0:ℕ) 1 = {1} by decide]
    field_simp
    ring
  · change Trivial.C P Y 2 0 2 + Trivial.C P Y 2 1 2 + Trivial.C P Y 2 2 2 = _
    rw [d,Trivial.C_even _ hp.1 (r := 1) rfl,Trivial.C_odd _ hp.1 (r := 0) rfl]
    norm_num [Trivial.gamma,gamma,denom,show Ioc (0:ℕ) 2 = {1,2} by decide,
      show Ioc (1:ℕ) 2 = {2} by decide]
    field_simp
    ring

theorem row_C (hp : Good P) (hy : Trivial.Generic P Y 2) (k : ℕ) (j : Fin (2+1)) :
    ∑ i, row P Y k i * Trivial.C P Y 2 i j =
      eigen P Y 2 j ^ k * Trivial.gamma P Y j.val := by
  induction k with
  | zero => simp [row_zero,sum_C hp hy]
  | succ k ih =>
    simp only [row_succ,Finset.sum_mul]
    rw [sum_comm]
    have h (i : Fin (2+1)) :
        ∑ l, row P Y k i * Trivial.M P Y 2 i l * Trivial.C P Y 2 l j =
          row P Y k i * Trivial.C P Y 2 i j * eigen P Y 2 j := by
      simp only [mul_assoc,← Finset.mul_sum]
      rw [← Matrix.mul_apply,Trivial.M_mul_C hp hy,mul_diagonal]
    simp_rw [h]
    rw [← Finset.sum_mul,ih,pow_succ]
    ring

theorem orbitMatrix_C (hp : Good P) (hy : Trivial.Generic P Y 2) (i j : Fin (2+1)) :
    (orbitMatrix P Y * Trivial.C P Y 2) i j =
      (eigen P Y 2 j / Y)^i.val * Trivial.gamma P Y j.val := by
  rw [Matrix.mul_apply]
  simp only [orbitMatrix,of_apply,div_mul_eq_mul_div,← Finset.sum_div,div_pow]
  rw [row_C hp hy]

theorem scaled_eigen_reflect (hp : P ≠ 0) (hy : Y ≠ 0) (hz : Z = P^3/Y) (j : Fin (2+1)) :
    eigen P Z 2 j / Z = eigen P Y 2 j.rev / Y := by
  rw [eigen_reflect hp hy hz,hz,show τ 2 = 3 by rfl]
  field_simp

theorem orbitMatrix_reflection (hp : Good P) (hy : Y ≠ 0) (hz : Z = P^3/Y)
    (hg : Trivial.Generic P Y 2) :
    orbitMatrix P Z * Trivial.reflection P Y Z 2 = orbitMatrix P Y := by
  have hg' := hg.reflect hp.1 hy hz
  have h : orbitMatrix P Z * Trivial.C P Z 2 * Trivial.reversal P Y Z 2 =
      orbitMatrix P Y * Trivial.C P Y 2 := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single j.rev]
    · rw [orbitMatrix_C hp hg',orbitMatrix_C hp hg,scaled_eigen_reflect hp.1 hy hz,
        Fin.rev_rev,Trivial.reversal,of_apply,Fin.rev_rev,ite_eq_left rfl]
      have ha := hg'.gamma_ne j.rev
      field_simp
    · intro l _ hl
      have hne : l.rev ≠ j := by
        intro he
        apply hl
        rw [← he,Fin.rev_rev]
      rw [Trivial.reversal,of_apply,ite_eq_right hne,mul_zero]
    simp
  rw [Trivial.reflection,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc,
    Trivial.C_mul_B hp hg,Matrix.mul_one]

end RamifiedSiegelSeries.Spherical.PrimeTwo

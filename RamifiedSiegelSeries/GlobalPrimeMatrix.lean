module

public import RamifiedSiegelSeries.GlobalPrimeOrbit

/-!
# Inversion of the three Hecke translates in genus two

For X = p^(2s), divide the ith Krylov row by X^i to work with the
classical averaging operator independent of s.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Matrix Finset

def orbitMatrix (P Y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => row P Y i.val j / Y^i.val

theorem trivial_M_two {P : ℂ} (hP : P ≠ 0) (hP' : P^2 ≠ 1) (Y : ℂ) :
    Gunji.Trivial.M P Y 2 =
      !![1, (P-1)/P, (P-1)/P;
         0, Y/P, Y*(P^2-1)/P^3;
         0, 0, Y^2/P^3] := by
  have h₁ : Ioc (0:ℕ) 1 = {1} := by decide
  have h₂ : Ioc (0:ℕ) 2 = {1,2} := by decide
  have h₃ : Ioc (1:ℕ) 2 = {2} := by decide
  have h : P^2 - 1 ≠ 0 := sub_ne_zero.mpr hP'
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Gunji.Trivial.M_apply,Gunji.Trivial.entry,Gunji.τ,h₁,h₂,h₃] <;>
    field_simp

theorem det_orbitMatrix {P Y : ℂ} (hP : P ≠ 0) (hP' : P^2 ≠ 1) (hY : Y ≠ 0) :
    (orbitMatrix P Y).det = (Y-1)^2 * (Y^2-P^2) / (P^7*Y^2) := by
  rw [det_fin_three]
  have sum3 (f : Fin (2+1) → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  simp only [orbitMatrix,Matrix.of_apply]
  norm_num only [Fin.val_zero,Fin.val_one]
  have h₂' : (2 : Fin (2+1)).val = 2 := rfl
  simp only [h₂']
  have row_two (j : Fin (2+1)) : row P Y 2 j =
      ∑ i, row P Y 1 i * Gunji.Trivial.M P Y 2 i j := rfl
  simp only [row_two,row_succ,row_zero,sum3,trivial_M_two hP hP']
  norm_num
  field_simp
  ring

variable (p : ℕ) [Fact p.Prime]

theorem p_ne : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem p_sq_ne : (p:ℂ)^2 ≠ 1 := by
  have h : 1 < p^2 := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)
  exact_mod_cast h.ne'

theorem X_ne (s : ℂ) : X p s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (p_ne p))

theorem norm_X {s : ℂ} (hs : s ∈ domain₂) : p < ‖X p s‖ := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  change 3/2 < s.re at hs
  rw [X,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  nth_rw 1 [← Real.rpow_one (p:ℝ)]
  apply Real.rpow_lt_rpow_of_exponent_lt hp
  norm_num
  linarith

def A (s : ℂ) := orbitMatrix p (X p s)

theorem det_A (s : ℂ) :
    (A p s).det = (X p s-1)^2 * (X p s^2-(p:ℂ)^2) / ((p:ℂ)^7*X p s^2) :=
  det_orbitMatrix (p_ne p) (p_sq_ne p) (X_ne p s)

theorem det_A_ne {s : ℂ} (hs : s ∈ domain₂) : (A p s).det ≠ 0 := by
  have h := norm_X p hs
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h₁ : X p s ≠ 1 := by
    intro he
    rw [he,norm_one] at h
    linarith
  have h₂ : X p s ^ 2 ≠ (p:ℂ)^2 := by
    intro he
    have he' := congrArg norm he
    rw [norm_pow,norm_pow,Complex.norm_natCast] at he'
    nlinarith
  rw [det_A]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h₁)) (sub_ne_zero.mpr h₂))
    (mul_ne_zero (pow_ne_zero _ (p_ne p)) (pow_ne_zero _ (X_ne p s)))

end RamifiedSiegelSeries.Spherical.PrimeTwo

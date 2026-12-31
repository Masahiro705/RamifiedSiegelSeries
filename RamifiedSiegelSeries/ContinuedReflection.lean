module

public import RamifiedSiegelSeries.Continued
public import RamifiedSiegelSeries.AllDegrees

/-!
# Point reflection as a polynomial identity

On the negative real axis all factors depending on the parameter are
regular. In the ungauged matrix the upper-right corner is one, so the
common scalar cannot vanish there. After cancellation, interpolation
extends the identity to every complex parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Polynomial Matrix

variable {q : ℝ} {n : ℕ}

private def sample (m : ℕ) : ℂ := ((-((m:ℝ)+1) : ℝ):ℂ)

private theorem sample_injective : Function.Injective sample := by
  intro a b h
  exact Nat.cast_injective (R := ℝ) (add_right_cancel
    (neg_injective (Complex.ofReal_injective h)))

private theorem sample_ne (m : ℕ) : sample m ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))

private theorem sample_regular (hq : 1 < q) (n m : ℕ) :
    Full.Regular q (sample m*q/(q:ℂ)^n) n := by
  intro k _
  have hq0 := zero_lt_one.trans hq
  have h : 0 < 1+q*(((m:ℝ)+1)*q/q^n)*(q^2)^k := by positivity
  simpa only [sample, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, neg_mul, neg_div, mul_neg,
    sub_neg_eq_add] using Complex.ofReal_ne_zero.mpr h.ne'

private theorem corner (q : ℝ) (u : ℂ) (n : ℕ) : fullM q u 1 n 0 (Fin.last n) = 1 := by
  simp [fullM, fullBlock_first, headFactor, cPoch]

theorem continuedScalar_ne_of {u : ℂ} (hq : 1 < q) (he : FullEigen q u n) :
    continuedScalar q u n ≠ 0 := by
  have h := congrArg (fun M : Square n => M 0 (Fin.last n)) (continued_eq_fullM_of hq he 1)
  rw [corner, continuedM, Matrix.smul_apply, smul_eq_mul] at h
  exact left_ne_zero_of_mul_eq_one h

/-- Point reflection in the polynomial ring. -/
theorem continuedMatrixPoly_reflect (hq : 1 < q) (β : ℂ) (n : ℕ)
    (i j : Fin (n+1)) (h : n ≤ i.val+j.val) :
    C (β^(2*j.val)) * continuedMatrixPoly q β n i j * C ((q:ℂ)^((n-1)*i.val)) =
      X^((i.val+j.val-n)/2) * C ((q:ℂ)^((n-1)*(i.val+j.val)/2)) *
        (C (β^(2*i.val)) * continuedMatrixPoly q β n i.rev j.rev) := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective sample_injective).mono ?_
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_pow, eval_X, continuedMatrixPoly_eval]
  have hr := sample_regular hq n m
  have he := fullEigen hq (sample_ne m) hr
  have hs := fullM_reflect hq (sample_ne m) hr β i j h
  rw [← continued_eq_fullM_of hq he β] at hs
  simp only [continuedM, Matrix.smul_apply, smul_eq_mul] at hs
  apply mul_left_cancel₀ (continuedScalar_ne_of hq he)
  linear_combination hs

/-- No regularity condition remains after removing the common scalar. -/
theorem continuedCore_reflect (hq : 1 < q) (u β : ℂ) (n : ℕ)
    (i j : Fin (n+1)) (h : n ≤ i.val+j.val) :
    β^(2*j.val) * continuedCore q u β n i j * (q:ℂ)^((n-1)*i.val) =
      u^((i.val+j.val-n)/2) * (q:ℂ)^((n-1)*(i.val+j.val)/2) *
        (β^(2*i.val) * continuedCore q u β n i.rev j.rev) := by
  have he := congrArg (eval u) (continuedMatrixPoly_reflect hq β n i j h)
  simpa only [eval_mul, eval_C, eval_pow, eval_X, continuedMatrixPoly_eval] using he

/-- Homogeneity preserves reflection after multiplication by the common scalar. -/
theorem continuedM_reflect (hq : 1 < q) (u β : ℂ) (n : ℕ)
    (i j : Fin (n+1)) (h : n ≤ i.val+j.val) :
    β^(2*j.val) * continuedM q u β n i j * (q:ℂ)^((n-1)*i.val) =
      u^((i.val+j.val-n)/2) * (q:ℂ)^((n-1)*(i.val+j.val)/2) *
        (β^(2*i.val) * continuedM q u β n i.rev j.rev) := by
  simp only [continuedM, Matrix.smul_apply, smul_eq_mul]
  linear_combination continuedScalar q u n *
    continuedCore_reflect hq u β n i j h


/-- Last-row formula for the polynomial part, without any regularity
hypotheses. The initial polynomial is evaluated in the reversed column. -/
theorem continuedCore_last (hq : 1 < q) (u β : ℂ) (n : ℕ) (j : Fin (n+1)) :
    continuedCore q u β n (Fin.last n) j * (q:ℂ)^((n-1)*n) =
      β^(2*n-j.val) * u^(j.val/2) * (q:ℂ)^((n-1)*(n+j.val)/2) *
        eval u (continuedCoeff q n (n-j.val)) := by
  have hs := continuedCore_reflect hq u 1 n (Fin.last n) j (by simp)
  rw [show (Fin.last n).rev = 0 by apply Fin.ext; simp, continuedCore_first,
    show j.rev.val = n-j.val by rw [Fin.val_rev]; omega, Fin.val_last,
    Nat.add_sub_cancel_left] at hs
  simp only [one_pow, one_mul] at hs
  have hb : continuedCore q u β n (Fin.last n) j =
      β^(2*n-j.val) * continuedCore q u 1 n (Fin.last n) j := by
    simp [continuedCore, two_mul]
  rw [hb, mul_assoc, hs]
  ring

end RamifiedSiegelSeries

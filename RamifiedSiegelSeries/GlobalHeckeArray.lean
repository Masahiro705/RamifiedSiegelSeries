module

public import RamifiedSiegelSeries.TrivialPivot
public import RamifiedSiegelSeries.SignedPivot
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-! # Reconstruction of both cusp matrices from the pivot recursion -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Gunji Finset

/-- Data of a symmetric elimination. The second parameter is the sum of
the residue character, and the third its value at minus one. -/
structure ArrayLaw (p a b : ℂ) (w : ℕ → ℕ → ℂ) : Prop where
  out : ∀ n i, n < i → w n i = 0
  zero : w 0 0 = 1
  one : w 1 0 = a ∧ w 1 1 = 1
  step : ∀ n i, w (n+2) i = (if i = 0 then 0 else w (n+1) (i-1)) +
    p^(n+1)*a*w (n+1) i + (p^(n+1)-1)*p^(n+1)*b*w n i

variable {p a b : ℂ} {w : ℕ → ℕ → ℂ}

theorem signed_law (hp : Good p) (κ : ℂ) : ArrayLaw p 0 κ (Signed.weight p κ) where
  out _ _ := Signed.weight_out p κ
  zero := Signed.weight_diag hp.1 _
  one := ⟨by simp [Signed.weight,entry],Signed.weight_diag hp.1 _⟩
  step n i := by simp only [Signed.weight_rec hp κ n i,mul_zero,zero_mul,add_zero]

theorem trivial_law (hp : Good p) : ArrayLaw p (p-1) 1 (Trivial.weight p) where
  out _ _ := Trivial.weight_out p
  zero := Trivial.weight_diag hp.1 _
  one := ⟨by
    rw [Trivial.weight,Trivial.entry]
    simp [τ,Nat.Ioc_succ_singleton]
    field_simp [hp.1],Trivial.weight_diag hp.1 _⟩
  step n i := by simp only [Trivial.weight_rec hp n i,mul_one]

def transform (w : ℕ → ℕ → ℂ) (n : ℕ) (X : ℂ) :=
  ∑ i ∈ range (n+1), X^i * w n i

theorem ArrayLaw.recursion (h : ArrayLaw p a b w) (X : ℂ) (n : ℕ) :
    transform w (n+2) X = (X+p^(n+1)*a)*transform w (n+1) X +
      (p^(n+1)-1)*p^(n+1)*b*transform w n X := by
  unfold transform
  simp only [h.step n,mul_add,sum_add_distrib]
  simp_rw [mul_left_comm (_ ^ _ : ℂ) (_ * _ : ℂ),← mul_sum]
  rw [sum_range_succ',sum_range_succ (fun i => X^i*w (n+1) i),
    sum_range_succ (fun i => X^i*w n i),sum_range_succ (fun i => X^i*w n i)]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,mul_zero,add_zero,
    h.out (n+1) (n+2) (by omega),h.out n (n+2) (by omega),h.out n (n+1) (by omega),
    pow_succ',mul_assoc X,← mul_sum]
  ring

open Polynomial in
theorem transform_inj {n : ℕ} {v : ℕ → ℕ → ℂ}
    (h : ∀ X : ℂ, X ≠ 0 → transform v n X = transform w n X) {i : ℕ} (hi : i ≤ n) :
    v n i = w n i := by
  let P (u : ℕ → ℕ → ℂ) := ∑ j ∈ range (n+1), X^j * Polynomial.C (u n j)
  have he : P v = P w := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono ?_
    intro x hx
    change eval x (P v) = eval x (P w)
    simpa only [P,eval_finsetSum,transform,eval_mul,eval_pow,eval_X,eval_C] using h x hx.2
  have hc (u) : (P u).coeff i = u n i := by
    simp [P,mem_range,hi]
  rw [← hc v,he,hc]

end RamifiedSiegelSeries.GlobalHecke

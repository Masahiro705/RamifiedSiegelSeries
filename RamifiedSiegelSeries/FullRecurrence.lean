module
public import RamifiedSiegelSeries.FullCertificate

/-! # Commutation with the unsquared q-Krawtchouk operator -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Full
open Finset
variable {q : ℝ} {t : ℂ} {n I R : ℕ}

theorem paired (hq : 1 < q) (ht : t ≠ 0) (hr : Regular q t n)
    (hI : 2*I ≤ n) (hR : 2*R < n) :
    let Q := (q:ℂ)^n
    let x := g q I
    let y := g q R
    let f := series q Q t n
    ((x-1)/t*(1-t*Q)*f (I-1) R 1 + (Q-x)*(1-t*Q)*f I R 1 =
      (Q/(q*y)-1)*f I (R+1) 0 + (Q-Q/(q*y))*f I R 0) ∧
    ((q*y-1)*f I R 0 + (Q-q*y)*t*f I (R+1) 0 =
      (Q/x-1)*(1-t*Q)*f I R 1 + (Q-Q/x)*(1-t*Q)*f (I-1) R 1) := by
  have hm : I+R < n := by omega
  have H (k : ℕ) := combine (nz hq) (gn hq I) (gn hq R) ht (pow_ne_zero k (bn hq))
    (hy' hq R) (hxy hq I R k) (right hq hR t I k) (center hq hR hr hm k)
    (left hq hr hm k) (cert_next hq hI t R k) (cert_now hq t n I R k)
  let F := cert q ((q:ℂ)^n) t I R
  have he : (∑ k ∈ range (n+1), (F (k+1) - F k)) = 0 := by
    rw [sum_range_sub]
    simp [F, cert, vanishL hq (show I < n+1 by omega)]
  constructor
  · have hs := sum_congr (s₁ := range (n+1)) rfl fun k _ => (H k).1
    rw [he, sum_sub_distrib, sub_eq_zero, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hs
    exact hs
  · have hs := sum_congr (s₁ := range (n+1)) rfl fun k _ => (H k).2
    rw [← mul_sum, he, mul_zero, sum_sub_distrib, sub_eq_zero, sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at hs
    exact hs

theorem series_swap (q Q t : ℂ) (n I R e : ℕ) :
    series q Q t n I R e = series q Q t n R I e :=
  sum_congr rfl fun _ _ => swap _ _ _ _ _ _ _

theorem even (q Q t : ℂ) (n I R : ℕ) :
    kernel q Q t n (2*I) (2*R) = t^I*series q Q t n I R 0 := by
  simp [kernel]

theorem odd (q Q t : ℂ) (n I R : ℕ) :
    kernel q Q t n (2*I+1) (2*R+1) = t^I*(1-t*Q)*series q Q t n I R 1 := by
  simp only [kernel, show (2*I+1)%2=1 by omega, show (2*R+1)%2=1 by omega,
    ite_true, show (2*I+1)/2=I by omega, show (2*R+1)/2=R by omega, pow_one]

private theorem even_pred (q Q t : ℂ) (ht : t ≠ 0) (n I R : ℕ) :
    (q^(2*I)-1)*kernel q Q t n (2*I-1) (2*R+1) =
    t^I*((g q I-1)/t*(1-t*Q)*series q Q t n (I-1) R 1) := by
  cases I with
  | zero => simp [g]
  | succ I =>
    rw [show 2*(I+1)-1=2*I+1 by omega, odd, Nat.add_sub_cancel, gm, pow_succ t I]
    field_simp

private theorem odd_pred (q Q t : ℂ) (n I R : ℕ) :
    (Q-Q/q^(2*I))*kernel q Q t n (2*R+1) (2*I-1) =
    t^R*((Q-Q/g q I)*(1-t*Q)*series q Q t n (I-1) R 1) := by
  cases I with
  | zero => simp [g]
  | succ I =>
    rw [show 2*(I+1)-1=2*I+1 by omega, odd, Nat.add_sub_cancel, gm, series_swap _ _ _ _ R I]
    ring

theorem recurrence (hq : 1 < q) (ht : t ≠ 0) (hr : Regular q t n) :
    Recurrence q ((q:ℂ)^n) t n := by
  intro i r hi hr'
  by_cases hh : i%2 = r%2
  · have h₁ : ((q:ℂ)^i-1)*kernel q ((q:ℂ)^n) t n (i-1) r = 0 := by
      by_cases h : i = 0
      · simp [h]
      simp [kernel, show (i-1)%2 ≠ r%2 by omega]
    have h₂ : ((q:ℂ)^n-(q:ℂ)^n/(q:ℂ)^r)*kernel q ((q:ℂ)^n) t n i (r-1) = 0 := by
      by_cases h : r = 0
      · simp [h]
      simp [kernel, show i%2 ≠ (r-1)%2 by omega]
    rw [h₁, h₂]
    simp [kernel, show (i+1)%2 ≠ r%2 by omega, show i%2 ≠ (r+1)%2 by omega]
  rcases show (∃ I R, i=2*I ∧ r=2*R+1) ∨ (∃ I R, i=2*R+1 ∧ r=2*I) by
    by_cases h : i%2=0
    · exact .inl ⟨i/2,r/2,by omega,by omega⟩
    · exact .inr ⟨r/2,i/2,by omega,by omega⟩ with ⟨I,R,rfl,rfl⟩ | ⟨I,R,rfl,rfl⟩
  · have h := (paired hq ht hr hi.le (show 2*R < n by omega)).1
    rw [even_pred _ _ _ ht, odd, show 2*R+1+1=2*(R+1) by omega, even, Nat.add_sub_cancel,
      even, pow_succ' (q:ℂ) (2*R), ← gm, ← gm]
    linear_combination (norm := ring) t^I*h
  · have h := (paired hq ht hr hr' (show 2*R < n by omega)).2
    rw [odd_pred, Nat.add_sub_cancel, even, show 2*R+1+1=2*(R+1) by omega, even, odd,
      series_swap _ _ _ _ R I 0, series_swap _ _ _ _ (R+1) I, series_swap _ _ _ _ R I 1,
      pow_succ' (q:ℂ) (2*R), ← gm, ← gm, pow_succ t R]
    linear_combination (norm := ring) t^R*h

end RamifiedSiegelSeries.Full

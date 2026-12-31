module
public import RamifiedSiegelSeries.AllDegrees
public import RamifiedSiegelSeries.Continued

/-! # The terminating ₄φ₃ in the original parameters

The column is read from the right. With i = 2I + e and n-j = 2R + e,
the upper parameters q^(2I) and q^(2R) terminate the sum. The lower
parameters include the adjacent powers q^(n-e) and q^(n-1-e).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset

def rawTerm (q u : ℂ) (n I R e k : ℕ) : ℂ :=
  let b := (q^2)⁻¹
  let Q := q^n
  b^k * cPoch b (u*q^(n+1)) k * cPoch b (Q/(u*q)) k *
    cPoch b (q^(2*I)) k * cPoch b (q^(2*R)) k /
    (cPoch b b k * cPoch b (Q/q^e) k * cPoch b (Q/q^(e+1)) k *
      cPoch b (q^(2*(I+R+e))/q) k)

def rawSeries (q u : ℂ) (n I R e : ℕ) : ℂ :=
  ∑ k ∈ range (min I R+1), rawTerm q u n I R e k

namespace Full

variable {q : ℝ} {u β : ℂ} {I R e n : ℕ}

private theorem lower_pair (q Q : ℂ) (he : e ≤ 1) (k : ℕ) :
    cPoch (b q) (Q/q) k * cPoch (b q) Q (k+e) =
      (1-Q)^e * cPoch (b q) (Q/q^e) k * cPoch (b q) (Q/q^(e+1)) k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h|h
  · subst e
    simp [mul_comm]
  · subst e
    rw [ps, mul_comm (cPoch (b q) Q k), tshift]
    simp only [b, pow_one, div_eq_mul_inv]
    ring

private theorem unpack (X Y Z W V a h : ℂ) :
    X / (Y * (a * Z * W)) * (h / V) = a⁻¹ * h * (X / (Y * Z * W * V)) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem term_raw (hq : 1 < q) (u : ℂ) (he : e ≤ 1) (n I R k : ℕ) :
    term q ((q:ℂ)^n) (u*q/(q:ℂ)^n) I R e k =
      (((1-(q:ℂ)^n)^e)⁻¹ * headFactor q (u*q/(q:ℂ)^n) (I+R+e)) *
        rawTerm q u n I R e k := by
  have h := pow_ne_zero n (nz hq)
  have h₁ : u*q/(q:ℂ)^n * ((q:ℂ)^n)^2 = u*(q:ℂ)^(n+1) := by
    rw [pow_succ (q:ℂ) n]
    field_simp
  have h₂ : 1 / (u*q/(q:ℂ)^n) = (q:ℂ)^n/(u*q) := by rw [one_div, inv_div]
  unfold term tailFactor
  rw [mul_assoc (cPoch (b q) (b q) k), lower_pair _ _ he, h₁, h₂, gm, gm, gm]
  exact unpack _ _ _ _ _ _ _

theorem series_raw (hq : 1 < q) (u : ℂ) (he : e ≤ 1) (hm : min I R ≤ n) :
    series q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n I R e =
      (((1-(q:ℂ)^n)^e)⁻¹ * headFactor q (u*q/(q:ℂ)^n) (I+R+e)) *
        rawSeries q u n I R e := by
  symm
  unfold rawSeries
  rw [mul_sum]
  simp_rw [← term_raw hq u he]
  refine sum_subset (range_mono (Nat.succ_le_succ hm)) ?_
  intro k _ hk
  rw [mem_range] at hk
  by_cases hI : I < k
  · exact vanishL hq hI _ _ _ _
  · exact vanishR hq (show R < k by omega) _ _ _ _

theorem kernel_raw (hq : 1 < q) (u : ℂ) (he : e ≤ 1) (hm : min I R ≤ n) :
    kernel q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n (2*I+e) (2*R+e) =
      let t := u*q/(q:ℂ)^n
      t^I * ((1-t*(q:ℂ)^n)/(1-(q:ℂ)^n))^e * headFactor q t (I+R+e) *
        rawSeries q u n I R e := by
  simp only [kernel, show (2*I+e)%2=e by omega, show (2*R+e)%2=e by omega, ite_true,
    show (2*I+e)/2=I by omega, show (2*R+e)/2=R by omega]
  rw [series_raw hq u he hm, div_pow _ (1-(q:ℂ)^n) e]
  simp only [div_eq_mul_inv]
  ring

end Full

theorem continued_eq_fullM {q : ℝ} {u : ℂ} {n : ℕ} (hq : 1 < q) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (β : ℂ) :
    continuedM q u β n = fullM q u β n :=
  continued_eq_fullM_of hq (fullEigen hq hu hr) β

end RamifiedSiegelSeries

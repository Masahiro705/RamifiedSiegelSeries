module

public import RamifiedSiegelSeries.RawPrefactor

/-!
# Denominators of the original terminating series

Every division in the original expression is regular under the same
finite exclusions as the reversed kernel. In particular the two adjacent
denominator parameters are only used through the termination index.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

open Finset

/-- Nonvanishing of the scalar, prefactor and summand denominators, in
that order. The powers `e*d` suppress the correction outside the odd-odd
block, even at `u = 1`. -/
def RawRegular (q u : ℂ) (N e d I J R : ℕ) : Prop :=
  let b := (q^2)⁻¹
  let a := q^(2*N)
  let Q := q^(2*N+e+d)
  q ≠ 0 ∧ u ≠ 0 ∧
  cPoch b (Q/(u*q^2)) N ≠ 0 ∧ (1-1/u)^(e*d) ≠ 0 ∧
  cPoch b b J * cPoch b (1/q^(1+2*d)) J ≠ 0 ∧
  cPoch b (b*q^d/(u*q^e)) I ≠ 0 ∧
  cPoch b (a*q^(2*e)/q * (q^2)^I) J ≠ 0 ∧
  ∀ k : ℕ, k ≤ min I R →
    cPoch b b k * cPoch b (Q/q^e) k * cPoch b (Q/q^(e+1)) k *
      cPoch b (q^(2*(I+R+e))/q) k ≠ 0

namespace Raw

open Full

variable {q : ℝ} {u : ℂ} {N e d I J R : ℕ}

private theorem lower_ne (hq : 1 < q) (a m k : ℕ) (h : ∀ r : ℕ, r < k → a ≠ m + 2*r) :
    cPoch (b q) ((q : ℂ)^a/(q : ℂ)^m) k ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun r hr ↦ ?_
  rw [bg, gm, ← div_eq_mul_inv, div_div, ← pow_add]
  exact gap' hq (h r (mem_range.mp hr))

private theorem factor_ne {x y : ℂ} (hy : 1-y ≠ 0) (h : x = y⁻¹) : 1-x ≠ 0 := by
  rw [h]
  exact sub_ne_zero.mpr (fun h' ↦ hy (by rw [← inv_eq_one.mp h'.symm, sub_self]))

theorem rawTerm_den_ne (hq : 1 < q) {k : ℕ} (hi : I ≤ N) (hk : k ≤ min I R) (e d : ℕ) :
    let Q := (q : ℂ)^(2*N+e+d)
    cPoch (b q) (b q) k * cPoch (b q) (Q/(q : ℂ)^e) k *
      cPoch (b q) (Q/(q : ℂ)^(e+1)) k * cPoch (b q) ((q : ℂ)^(2*(I+R+e))/q) k ≠ 0 := by
  dsimp only
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · simpa [b] using lower_ne hq 0 2 k (by intros; omega)
  · exact lower_ne hq _ _ k (by intros; omega)
  · exact lower_ne hq _ _ k (by intros; omega)
  · simpa only [pow_one] using lower_ne hq (2*(I+R+e)) 1 k (by intros; omega)

end Raw

/-- All the original denominators are nonzero under the hypotheses of
`rawPrefactor_eq`, with no infinite family of exclusions. -/
theorem raw_regular {q : ℝ} {u : ℂ} {N e d I J R : ℕ}
    (hq : 1 < q) (hu : u ≠ 0) (he : e ≤ 1) (hd : d ≤ 1)
    (hi : I ≤ N) (hj : J + R = N)
    (hr : Full.Regular q (u*q/(q : ℂ)^(2*N+e+d)) (2*N+e+d)) :
    RawRegular q u N e d I J R := by
  have hq0 := Full.nz hq
  refine ⟨hq0, hu, ?_, ?_, mul_ne_zero ?_ ?_, ?_, Raw.odd_ne hq N e I J,
    fun k hk ↦ Raw.rawTerm_den_ne hq hi hk e d⟩
  · refine prod_ne_zero_iff.mpr fun k hk ↦ ?_
    rw [mem_range] at hk
    apply Raw.factor_ne (hr k (by omega))
    rw [inv_pow]
    field_simp
  · by_cases hz : e = 0 ∨ d = 0
    · rcases hz with h|h <;> simp [h]
    apply pow_ne_zero
    apply Raw.factor_ne (hr N (by omega))
    rw [show e = 1 by omega, show d = 1 by omega, pow_succ, pow_succ _ (2*N), pow_mul]
    field_simp
  · simpa [Full.b] using Raw.lower_ne hq 0 2 J (by intros; omega)
  · simpa only [pow_zero, Full.b] using Raw.lower_ne hq 0 (1+2*d) J (by intros; omega)
  · refine prod_ne_zero_iff.mpr fun k hk ↦ ?_
    rw [mem_range] at hk
    apply Raw.factor_ne (hr (N+e+k) (by omega))
    rw [inv_pow, pow_add _ (2*N+e), pow_add _ (2*N), pow_mul _ 2 N, pow_add, pow_add _ N,
      ← pow_mul _ 2 e, show 2*e = e+e by omega, pow_add _ e]
    field_simp

end RamifiedSiegelSeries

module

public import RamifiedSiegelSeries.GunjiCollision
public import RamifiedSiegelSeries.Regularity

/-!
# Transfer under exactly the original denominator conditions

Row I = N in the two blocks (0, n mod 2) and (n mod 2, 0) detects
all forbidden powers for the kernel, except in degree one. In that
degree the cusp matrix is diagonal and transfer follows from parity.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {q : ℝ} {u χ x β : ℂ} {n N e d k : ℕ}

/-- Nonvanishing of the original scalar, prefactor and summand
denominators in every admissible parity block. -/
def RawDomain (q u : ℂ) (n : ℕ) : Prop :=
  ∀ N e d I J R : ℕ, 2*N+e+d = n → e ≤ 1 → d ≤ 1 → I ≤ N → J+R = N →
    RawRegular q u N e d I J R

private theorem inv_ne_sub {x y : ℂ} (hy : 1-y ≠ 0) (h : y = x⁻¹) : 1-x ≠ 0 :=
  sub_ne_zero.mpr fun he => hy (by rw [h,← he,inv_one,sub_self])

private theorem first_factors (hr : RawRegular q u N e d N 0 N) (hk : k < N) :
    1 - q*(u*q/(q:ℂ)^(2*N+e+d))*((q:ℂ)^2)^k ≠ 0 := by
  obtain ⟨hq,hu,hs,_⟩ := hr
  apply inv_ne_sub (prod_ne_zero_iff.mp hs k (mem_range.mpr hk))
  rw [inv_pow]
  field_simp

private theorem last_factors (hr : RawRegular q u N e d N 0 N) (hk : k < N) :
    1 - q*(u*q/(q:ℂ)^(2*N+e+d))*((q:ℂ)^2)^(N+e+k) ≠ 0 := by
  obtain ⟨hq,hu,_,_,_,hs,_⟩ := hr
  apply inv_ne_sub (prod_ne_zero_iff.mp hs k (mem_range.mpr hk))
  rw [inv_pow,pow_add _ (2*N+e),pow_add _ (2*N),pow_mul _ 2 N,pow_add,pow_add _ N,
      ← pow_mul _ 2 e,show 2*e = e+e by omega,pow_add _ e]
  field_simp

theorem RawDomain.nonzero (h : RawDomain q u n) : u ≠ 0 :=
  (h (n/2) 0 (n%2) 0 0 (n/2) (by omega) (by omega) (by omega) (by omega) (zero_add _)).2.1

theorem RawDomain.regular (h : RawDomain q u n) (hn : n ≠ 1) :
    Full.Regular q (u*q/(q:ℂ)^n) n := by
  intro k hk
  let N := n/2
  let d := n%2
  have ht : 2*N+0+d = n := by unfold N d; omega
  have hs : 2*N+d+0 = n := by omega
  have hd : d ≤ 1 := by unfold d; omega
  have h₀ := h N 0 d N 0 N ht (by omega) hd le_rfl (zero_add N)
  have h₁ := h N d 0 N 0 N hs hd (by omega) le_rfl (zero_add N)
  by_cases hl : k < N
  · simpa only [ht] using first_factors h₀ hl
  by_cases hm : k < 2*N
  · simpa only [ht, show N+0+(k-N) = k by omega] using
      last_factors h₀ (show k-N < N by omega)
  simpa only [hs,show N+d+(k-(N+d)) = k by omega] using
    last_factors h₁ (show k-(N+d) < N by omega)

theorem rawDomain_iff (hq : 1 < q) (hn : n ≠ 1) :
    RawDomain q u n ↔ u ≠ 0 ∧ Full.Regular q (u*q/(q:ℂ)^n) n := by
  refine ⟨fun h => ⟨h.nonzero,h.regular hn⟩,?_⟩
  rintro ⟨hu,hr⟩ N e d I J R rfl he hd hi hj
  exact raw_regular hq hu he hd hi hj hr

private theorem degree_one (hq : 1 < q) (hx : x ≠ 0) (χ β u : ℂ) :
    (M q ((q:ℂ)^(1+1)/x) χ 1)ᵀ * rawMatrix q u β 1 =
      ((q:ℂ)^τ 1 / x^1) • (rawMatrix q u β 1 * (M q x χ 1)ᵀ) := by
  have hq0 := Full.nz hq
  ext i j
  have cases : ∀ l : Fin (1+1), l = 0 ∨ l = 1 := by decide
  rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,entry,τ,rawMatrix] <;> field_simp
  simp

/-- The transfer in the original terminating-series coordinates needs
only the original finite set of denominator exclusions. -/
theorem raw_transfer_of_domain (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hX : x^2 = (q:ℂ)^(n+1)*u) (hr : RawDomain q u n) :
    (M q ((q:ℂ)^(n+1)/x) χ n)ᵀ * rawMatrix q u β n =
      ((q:ℂ)^τ n / x^n) • (rawMatrix q u β n * (M q x χ n)ᵀ) := by
  by_cases hn : n = 1
  · subst n
    exact degree_one hq (fun he => (mul_ne_zero (pow_ne_zero _ (Full.nz hq)) hr.nonzero)
      (by rw [← hX,he]; norm_num)) χ β u
  exact raw_transfer_collision hq hb hβ hr.nonzero hX (hr.regular hn)

end RamifiedSiegelSeries.Gunji

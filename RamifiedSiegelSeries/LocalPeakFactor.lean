module

public import RamifiedSiegelSeries.InsertionPeak
public import RamifiedSiegelSeries.DegreeStep

/-! # The principal term of a local step at the maximum exponent -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Insertion

@[to_additive]
private theorem prod_prefix {α : Type*} [CommMonoid α] {m j : ℕ} (hj : j ≤ m)
    (f : Fin m → α) (g : ℕ → α) (hf : ∀ i, i.val < j → f i = g i.val)
    (ht : ∀ i, j ≤ i.val → f i = 1) :
    ∏ i, f i = ∏ l ∈ range j, g l := by
  rw [← prod_subset (filter_subset (fun i : Fin m ↦ i.val < j) univ) (f := f) ?_]
  · apply prod_bij (fun i _ ↦ i.val)
    · exact fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2
    · exact fun _ _ _ _ h ↦ Fin.ext h
    · intro l hl
      have hl' := mem_range.mp hl
      exact ⟨⟨l, hl'.trans_le hj⟩, mem_filter.mpr ⟨mem_univ _, hl'⟩, rfl⟩
    · exact fun i hi ↦ hf i (mem_filter.mp hi).2
  · exact fun i hi hn ↦ ht i (le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hi, h⟩))

/-- Extract the common scale in the local principal term. A lowered exponent
in the suffix contributes one to the product and zero to the parity count. -/
theorem peak_factor (p : Params) (hz : p.z ≠ 0) (hp : p.T = 1)
    (a : ℕ → ℕ) (u : ℕ → ℂ) {m j e : ℕ} (hj : j ≤ m)
    (ha : ∀ l, l < j → a l ≤ e+1) (B : Fin m → ℕ) (w : Fin m → ℂ)
    (hb : ∀ i : Fin m, i.val < j → B i = a i.val)
    (hw : ∀ i : Fin m, i.val < j → w i = u i.val)
    (ht : ∀ i : Fin m, j ≤ i.val → B i + 1 = e) :
    Insertion.P p B w (e+1) * V p (r B (e+1)) (u j) = Peak.factor p a u e m j := by
  have hs (i : Fin m) (hi : j ≤ i.val) : e+1-B i = 2 := by
    have := ht i hi
    omega
  have hc : r B (e+1) = Peak.count a e j := by
    apply sum_prefix hj
    · intro i hi
      rw [hb i hi]
    · intro i hi
      simp [hs i hi]
  have hprod : (∏ i, (if (e+1-B i)%2 = 1 then p.g * w i else 1) *
      (p.q * p.z⁻¹ ^ (e+1-B i))) = ∏ l ∈ range j, Peak.atom p a u e l := by
    apply prod_prefix hj
    · intro i hi
      rw [hb i hi, hw i hi]
      rfl
    · intro i hi
      simp [hs i hi, Params.q, hz]
  have hpow (i : Fin m) : p.z ^ (B i + (e+1)) =
      p.q ^ e * (p.q * p.z⁻¹ ^ (e+1-B i)) := by
    have hle : B i ≤ e+1 := by
      rcases lt_or_ge i.val j with hi|hi
      · exact (hb i hi).trans_le (ha _ hi)
      · have := ht i hi
        omega
    rw [Params.q, ← mul_assoc, ← pow_succ, ← pow_mul, inv_pow, ← div_eq_mul_inv,
      eq_div_iff (pow_ne_zero _ hz), ← pow_add]
    congr 1
    omega
  have he : (∑ i, B i) + (e+1)*(m+2) = 2*(e+1) + ∑ i, (B i + (e+1)) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [prod_mul_distrib] at hprod
  rw [Insertion.P, hp, mul_one, he, pow_add p.z, pow_mul, ← prod_pow_eq_pow_sum,
    prod_congr rfl (fun i _ ↦ hpow i), prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, hc, Peak.factor, ← hprod, mul_pow p.pi, Params.q]
  ring

end RamifiedSiegelSeries.Local

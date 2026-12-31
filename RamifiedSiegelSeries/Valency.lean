module

public import RamifiedSiegelSeries.ValencyRecursion
public import RamifiedSiegelSeries.ValencyProduct

/-!
# The refined valency of a polar Grassmann space

The frame recursion determines all three indices by induction on the
dimension of the second plane. The three incoming weights in the product
formula sum to the number of choices of an additional basis vector.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset AtInfinity
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {m i j k t l : ℕ} {X : Submodule K V}
    [Fintype V] [Fintype K]

local notation "q" => (Fintype.card K : ℂ)

/-- Theorem 11.2, in independent dimensions k,t,l with j=k+t+l. -/
theorem refined_product (h : SplitOdd B m) (hx : X ∈ planes B i)
    (hk : k+t ≤ i) (hl : l ≤ m-i) :
    refined B X k t l = valency q m i k t l := by
  have hi : i ≤ m := (mem_planes.mp hx).1 ▸ isotropic_bound h (mem_planes.mp hx).2
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  generalize H : k+t+l = s
  induction s using Nat.strong_induction_on generalizing k t l with
  | ind s ih =>
    by_cases hj : k+t+l = 0
    · obtain ⟨rfl,rfl,rfl⟩ : k = 0 ∧ t = 0 ∧ l = 0 := by omega
      rw [refined_zero h hx,valency,← Complex.ofReal_natCast,gaussian_base hq,gaussian_base hq]
      simp [D,fac]
    have hstep := valency_step hq hi hk hl (Nat.pos_of_ne_zero hj)
    rw [Complex.ofReal_natCast] at hstep
    let r := k+t+l-1
    have hne : q^r * (q^(r+1)-1) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)) (sub_ne_zero.mpr ?_)
      exact_mod_cast (one_lt_pow₀ (Fintype.one_lt_card (α := K)) (Nat.succ_ne_zero r)).ne'
    apply mul_right_cancel₀ hne
    refine (refined_step h hx k t l (Nat.pos_of_ne_zero hj)).trans (Eq.trans ?_ hstep.symm)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · by_cases h0 : k = 0
      · simp [h0]
      rw [ih (k-1+t+l) (by omega) (k := k-1) (t := t) (l := l) (by omega) hl rfl]
    · by_cases h0 : t = 0
      · simp [h0]
      rw [ih (k+(t-1)+l) (by omega) (k := k) (t := t-1) (l := l) (by omega) hl rfl]
    · by_cases h0 : l = 0
      · simp [h0]
      rw [ih (k+t+(l-1)) (by omega) (k := k) (t := t) (l := l-1) hk (by omega) rfl]

/-- Sum over precisely the possible dimensions of the intersection. -/
theorem multiplicity_product (h : SplitOdd B m) (hx : X ∈ planes B i)
    (hk : k ≤ min i j) :
    (multiplicity B X j k : ℂ) =
      ∑ t ∈ Icc (j-k-(m-i)) (min (i-k) (j-k)), valency q m i k t (j-k-t) := by
  have hi : i ≤ m := (mem_planes.mp hx).1 ▸ isotropic_bound h (mem_planes.mp hx).2
  let s := (planes B j).filter fun Y => pairingRank B X Y = k
  let r := Icc (j-k-(m-i)) (min (i-k) (j-k))
  let f (Y : Submodule K V) := finrank K (X ⊓ Y : Submodule K V)
  have hm : Set.MapsTo f (s : Set _) (r : Set _) := by
    intro Y hy
    obtain ⟨hy,hk'⟩ := mem_filter.mp hy
    have H := pairing_bounds h hx hy
    dsimp only at H
    rw [hk'] at H
    apply mem_Icc.mpr
    unfold f
    omega
  change (#s : ℂ) = _
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  refine Eq.trans ?_ (refined_product (k := k) (t := t) (l := j-k-t) h hx (by omega) (by omega))
  rw [refined,show k+t+(j-k-t) = j by omega]
  simp only [s,filter_filter,f]

end RamifiedSiegelSeries.FiniteFourier

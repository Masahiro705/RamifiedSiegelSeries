module

public import RamifiedSiegelSeries.FiniteFourierRecursion
public import RamifiedSiegelSeries.GaussianRules

/-!
# A recursion for refined valencies

Write j+1 = k+t+l. Adjoining a column to a j-frame can increase the
pairing rank k, the intersection dimension t, or the residual dimension l.
Passing to planes divides out the ordered bases of the frame. The quotient
of successive basis counts is q^j (q^(j+1) - 1).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset AtInfinity
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {X : Submodule K V} {m i j k t l : ℕ}

/-- The valency of (11.3), with l = j - k - t. -/
def refined (B : V →ₗ[K] V →ₗ[K] K) (X : Submodule K V) (k t l : ℕ) : ℂ :=
  (((planes B (k+t+l)).filter fun Y => pairingRank B X Y = k ∧
    finrank K (X ⊓ Y : Submodule K V) = t).card : ℂ)

private def delta (k t a b : ℕ) : ℂ := if a = k ∧ b = t then 1 else 0

private theorem bases_step (Q : ℂ) (j : ℕ) :
    (∏ a ∈ range (j+1), (Q^(j+1)-Q^a)) =
    (Q^j * (Q^(j+1)-1)) * ∏ a ∈ range j, (Q^j-Q^a) := by
  have hp (r : ℕ) := frame_fac Q (le_refl r)
  have h0 : fac Q 0 = 1 := by simp [fac]
  simp only [Nat.sub_self, h0, mul_one] at hp
  rw [hp, hp, sum_range_succ, pow_add, show fac Q (j+1) = fac Q j * (Q^(j+1)-1) from
    prod_range_succ _ _]
  ring

private theorem delta_step (Q : ℂ) (m i j k t l a b : ℕ)
    (hj : k+t+l = j+1) (hab : a+b ≤ j) :
    step Q m i j (delta k t) a b =
      (if k=0 then 0 else delta (k-1) t a b * (Q^(2*m-j)-Q^(2*m-(i+l)))) +
      (if t=0 then 0 else delta k (t-1) a b * (Q^(i+l)-Q^j)) +
      (if l=0 then 0 else delta k t a b * (Q^(2*m-(i+(l-1)))-Q^(i+(l-1)))) := by
  let d := i+j-a-b
  have ha : delta k t (a+1) b * (Q^(2*m-j)-Q^(2*m-d)) =
      if k=0 then 0 else delta (k-1) t a b * (Q^(2*m-j)-Q^(2*m-(i+l))) := by
    by_cases he : a+1 = k ∧ b = t
    · rw [show d = i+l by unfold d; omega]
      simp [delta, ← he.1, he.2]
    by_cases hk : k = 0
    · simp [delta,hk]
    · simp [delta,he,hk,show ¬(a = k-1 ∧ b = t) by omega]
  have hb : delta k t a (b+1) * (Q^d-Q^j) =
      if t=0 then 0 else delta k (t-1) a b * (Q^(i+l)-Q^j) := by
    by_cases he : a = k ∧ b+1 = t
    · rw [show d = i+l by unfold d; omega]
      simp [delta, he.1, ← he.2]
    by_cases ht : t = 0
    · simp [delta,ht]
    · simp [delta,he,ht,show ¬(a = k ∧ b = t-1) by omega]
  have hc : delta k t a b * (Q^(2*m-d)-Q^d) =
      if l=0 then 0 else delta k t a b * (Q^(2*m-(i+(l-1)))-Q^(i+(l-1))) := by
    by_cases he : a = k ∧ b = t
    · rw [show d = i+(l-1) by unfold d; omega, ite_eq_right (by omega : l ≠ 0)]
    simp [delta,he]
  rw [← ha,← hb,← hc]
  dsimp only [step, d]
  ring

private theorem sum_delta (B : V →ₗ[K] V →ₗ[K] K) (X : Submodule K V)
    (k t l : ℕ) :
    (∑ Y ∈ planes B (k+t+l), pairWeight B X Y (delta k t)) = refined B X k t l := by
  exact sum_boole _ _

variable [Fintype K]
local notation "q" => (Fintype.card K : ℂ)

theorem refined_zero (h : SplitOdd B m) (hx : X ∈ planes B i) : refined B X 0 0 0 = 1 := by
  rw [refined, refined_multiplicity h hx]
  simp [pairSum, frameSum]

private theorem plane_step (h : SplitOdd B m) (hx : X ∈ planes B i)
    (j : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ Y ∈ planes B (j+1), pairWeight B X Y f) * (q^j * (q^(j+1)-1)) =
    ∑ Y ∈ planes B j, pairWeight B X Y (step q m i j f) := by
  have hh (r : ℕ) (g : ℕ → ℕ → ℂ) :
      (∑ Y ∈ planes B r, pairWeight B X Y g) * (∏ a ∈ range r, (q^r-q^a)) =
        frameSum q m i r g := by
    rw [← weighted_stratum B r r (fun Y => pairWeight B X Y g),
      frameSum_eq h (mem_planes.mp hx).2, (mem_planes.mp hx).1]
  have hn : (∏ a ∈ range j, (q^j-q^a)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
    exact_mod_cast (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K)) (mem_range.mp ha)).ne'
  apply mul_right_cancel₀ hn
  rw [mul_assoc, ← bases_step, hh, hh, frameSum]

/-- The three predecessors of (k,t,l). Each term vanishes when its
corresponding index is zero. -/
theorem refined_step (h : SplitOdd B m) (hx : X ∈ planes B i) (k t l : ℕ)
    (hj : 0 < k+t+l) :
    let j := k+t+l-1
    refined B X k t l * (q^j * (q^(j+1)-1)) =
      (if k=0 then 0 else refined B X (k-1) t l * (q^(2*m-j)-q^(2*m-(i+l)))) +
      (if t=0 then 0 else refined B X k (t-1) l * (q^(i+l)-q^j)) +
      (if l=0 then 0 else refined B X k t (l-1) * (q^(2*m-(i+(l-1)))-q^(i+(l-1)))) := by
  let j := k+t+l-1
  have hs : k+t+l = j+1 := by unfold j; omega
  dsimp only
  rw [← sum_delta, hs, Nat.add_sub_cancel, plane_step h hx]
  have hr (a b c : ℕ) (hc : a+b+c=j) :
      refined B X a b c = ∑ Y ∈ planes B j, pairWeight B X Y (delta a b) := by
    rw [← sum_delta, hc]
  have ha : (if k=0 then 0 else refined B X (k-1) t l * (q^(2*m-j)-q^(2*m-(i+l)))) =
      (∑ Y ∈ planes B j, if k=0 then 0 else
        pairWeight B X Y (delta (k-1) t) * (q^(2*m-j)-q^(2*m-(i+l)))) := by
    rw [sum_ite_irrel]
    split
    · simp
    · rw [hr (k-1) t l (by omega), sum_mul]
  have hb : (if t=0 then 0 else refined B X k (t-1) l * (q^(i+l)-q^j)) =
      (∑ Y ∈ planes B j, if t=0 then 0 else
        pairWeight B X Y (delta k (t-1)) * (q^(i+l)-q^j)) := by
    rw [sum_ite_irrel]
    split
    · simp
    · rw [hr _ _ _ (by omega), sum_mul]
  have hc : (if l=0 then 0 else refined B X k t (l-1) *
        (q^(2*m-(i+(l-1)))-q^(i+(l-1)))) =
      (∑ Y ∈ planes B j, if l=0 then 0 else
        pairWeight B X Y (delta k t) * (q^(2*m-(i+(l-1)))-q^(i+(l-1)))) := by
    rw [sum_ite_irrel]
    split
    · simp
    · rw [hr _ _ _ (by omega), sum_mul]
  rw [ha,hb,hc, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun Y hY => ?_
  obtain ⟨hk,_,ht⟩ := pairing_bounds h hx hY
  exact delta_step q m i j k t l _ _ hs (by omega)

end RamifiedSiegelSeries.FiniteFourier

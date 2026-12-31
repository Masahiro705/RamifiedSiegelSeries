module

public import RamifiedSiegelSeries.GlobalQuadricCoordinates
public import Mathlib.NumberTheory.Divisors

/-!
# Counting the integral genus-two quadric in a box

Project to three coordinates. For a nonzero value of the remaining
product a signed divisor determines the whole fiber. Switching products
leaves a union of four coordinate planes to be counted separately.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Finset

namespace Quadric

variable {N : ℕ} {K ε : ℝ}

def box (N : ℕ) := Icc (-(N:ℤ)) (N:ℤ)

theorem box_card (hN : 1 ≤ N) : ((box N).card : ℝ) ≤ 3 * N := by
  have h : (box N).card ≤ 3*N := by
    rw [box,Int.card_Icc]
    omega
  exact_mod_cast h

theorem mem_box {x : ℤ} (h : x.natAbs ≤ N) : x ∈ box N := by
  rw [box,mem_Icc]
  omega

theorem K_pos (hτ : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ K * (m:ℝ)^ε) : 0 < K := by
  have h := hτ 1 (by decide)
  simp at h
  exact lt_of_lt_of_le zero_lt_one h

theorem signed_code {x y : ℤ}
    (h : (x.natAbs,decide (0 ≤ x)) = (y.natAbs,decide (0 ≤ y))) : x = y := by
  simp only [Prod.mk.injEq,decide_eq_decide] at h
  omega

theorem divisor_bound (hε : 0 ≤ ε)
    (hτ : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ K * (m:ℝ)^ε)
    {m : ℕ} (hm : m ≠ 0) (h : m ≤ N^2) :
    ((m.divisors ×ˢ (univ : Finset Bool)).card : ℝ) ≤ 2 * K * (N:ℝ)^(2*ε) := by
  have hk := K_pos hτ
  have hp := (hτ m (Nat.pos_of_ne_zero hm)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg m)
        (show (m:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast h) hε) hk.le)
  rw [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_two]
  linarith

theorem regular (hε : 0 ≤ ε)
    (hτ : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ K * (m:ℝ)^ε)
    (hN : 1 ≤ N) (T : Finset (oriented 2)) (a b c d e : oriented 2 → ℤ)
    (ha : ∀ v ∈ T, (a v).natAbs ≤ N) (hb : ∀ v ∈ T, (b v).natAbs ≤ N)
    (hc : ∀ v ∈ T, (c v).natAbs ≤ N) (hd : ∀ v ∈ T, (d v).natAbs ≤ N)
    (he : ∀ v ∈ T, (e v).natAbs ≤ N) (hn : ∀ v ∈ T, a v * e v ≠ 0)
    (heq : ∀ v, a v * e v + b v ^ 2 + c v * d v = 0)
    (hi : ∀ v w, a v = a w → b v = b w → c v = c w → d v = d w → e v = e w → v = w) :
    (T.card : ℝ) ≤ 54 * K * (N:ℝ)^(3 + 2*ε) := by
  have hk := K_pos hτ
  let π := fun v => (b v,c v,d v)
  let U := box N ×ˢ box N ×ˢ box N
  have hu : Set.MapsTo π T U := fun v hv =>
    mem_product.mpr ⟨mem_box (hb v hv),mem_product.mpr ⟨mem_box (hc v hv),mem_box (hd v hv)⟩⟩
  have hf (z : ℤ × ℤ × ℤ) :
      ((T.filter fun v => π v = z).card : ℝ) ≤ 2 * K * (N:ℝ)^(2*ε) := by
    let V := T.filter fun v => π v = z
    rcases V.eq_empty_or_nonempty with hv|⟨w,hw⟩
    · rw [show (T.filter fun v => π v = z) = ∅ from hv,card_empty,Nat.cast_zero]
      positivity
    have hw' := (mem_filter.mp hw).1
    let m := (a w * e w).natAbs
    have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr (hn w hw')
    have hm' : m ≤ N^2 := by
      rw [show m = _ from Int.natAbs_mul _ _,sq]
      exact Nat.mul_le_mul (ha w hw') (he w hw')
    have same (x y) (hx : x ∈ V) (hy : y ∈ V) :
        b x = b y ∧ c x = c y ∧ d x = d y ∧ a x * e x = a y * e y := by
      have he' := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      simp only [π,Prod.mk.injEq] at he'
      refine ⟨he'.1,he'.2.1,he'.2.2,?_⟩
      have h := heq x
      rw [he'.1,he'.2.1,he'.2.2] at h
      linarith [heq y]
    apply le_trans _ (divisor_bound hε hτ hm hm')
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun v => ((a v).natAbs,decide (0 ≤ a v)))
    · intro x hx
      have hp := (same x w hx hw).2.2.2
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hm⟩,mem_univ _⟩
      unfold m
      rw [← hp,Int.natAbs_mul]
      exact dvd_mul_right _ _
    · intro x hx y hy hxy
      obtain ⟨h₁,h₂,h₃,h₄⟩ := same x y hx hy
      have h₀ := signed_code hxy
      apply hi x y h₀ h₁ h₂ h₃
      rw [← h₀] at h₄
      exact mul_left_cancel₀ (left_ne_zero_of_mul (hn x (mem_filter.mp hx).1)) h₄
  have hbox := box_card hN
  calc
    (T.card : ℝ) = ∑ z ∈ U, ((T.filter fun v => π v = z).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise hu,Nat.cast_sum]
    _ ≤ ∑ _z ∈ U, 2 * K * (N:ℝ)^(2*ε) := sum_le_sum fun z _ => hf z
    _ ≤ (3*(N:ℝ)) * (3*N * (3*N)) * (2 * K * (N:ℝ)^(2*ε)) := by
      simp only [U,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
      gcongr
    _ = 54 * K * (N:ℝ)^(3 + 2*ε) := by
      rw [Real.rpow_add (by exact_mod_cast (show 0 < N from hN)),Real.rpow_ofNat]
      ring

theorem plane_code {x y z w : ℤ} (hx : x * y = 0) (hz : z * w = 0)
    (h : (x+y,decide (x = 0)) = (z+w,decide (z = 0))) :
    x = z ∧ y = w := by
  simp only [Prod.mk.injEq,decide_eq_decide] at h
  rw [mul_eq_zero] at hx hz
  omega

theorem plane_box {x y : ℤ} (hx : x.natAbs ≤ N) (hy : y.natAbs ≤ N) (h : x*y = 0) :
    (x+y,decide (x = 0)) ∈ box N ×ˢ (univ : Finset Bool) := by
  refine mem_product.mpr ⟨mem_box ?_,mem_univ _⟩
  rw [mul_eq_zero] at h
  change (x+y).natAbs ≤ N
  omega

theorem singular (hε : 0 ≤ ε) (hN : 1 ≤ N) (T : Finset (oriented 2))
    (hT : ∀ v ∈ T, ∀ i, (v.val i).natAbs ≤ N)
    (he : ∀ v ∈ T, A v * E v = 0) (hd : ∀ v ∈ T, C v * D v = 0) :
    (T.card : ℝ) ≤ 36 * (N:ℝ)^(3 + 2*ε) := by
  let U := box N ×ˢ (univ : Finset Bool)
  let f := fun v => ((A v + E v,decide (A v = 0)),C v + D v,decide (C v = 0))
  have hf : Set.MapsTo f T (show Finset _ from U ×ˢ U) := fun v hv =>
    mem_product.mpr ⟨plane_box (hT v hv _) (hT v hv _) (he v hv),
      plane_box (hT v hv _) (hT v hv _) (hd v hv)⟩
  have hb (v) (hv : v ∈ T) : B v = 0 := by
    have h := equation v
    rw [he v hv,hd v hv,zero_add,add_zero] at h
    exact eq_zero_of_pow_eq_zero h
  have hi : Set.InjOn f T := by
    intro v hv w hw h
    obtain ⟨ha,he'⟩ := plane_code (he v hv) (he w hw) (congrArg Prod.fst h)
    obtain ⟨hc,hd'⟩ := plane_code (hd v hv) (hd w hw) (congrArg Prod.snd h)
    exact ext ha ((hb v hv).trans (hb w hw).symm) hc hd' he'
  have hbox := box_card hN
  calc
    (T.card : ℝ) ≤ ((U ×ˢ U).card : ℝ) := Nat.cast_le.mpr (card_le_card_of_injOn f hf hi)
    _ ≤ (3*(N:ℝ)*2) * (3*N*2) := by
      simp only [U,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
      gcongr
    _ = 36 * (N:ℝ)^(2:ℝ) := by rw [Real.rpow_two]; ring
    _ ≤ 36 * (N:ℝ)^(3 + 2*ε) := by
      have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
      gcongr
      linarith

end Quadric

open Quadric in
/-- A divisor estimate gives the sharp power of the box side, up to 2ε. -/
theorem quadric_count {K ε : ℝ} (hε : 0 ≤ ε)
    (hτ : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ K * (m:ℝ)^ε)
    {N : ℕ} (hN : 1 ≤ N) (T : Finset (oriented 2))
    (hT : ∀ v ∈ T, ∀ i, (v.val i).natAbs ≤ N) :
    (T.card : ℝ) ≤ (108 * K + 36) * (N:ℝ)^(3 + 2*ε) := by
  let P := fun v => Quadric.A v * Quadric.E v ≠ 0
  let Q := fun v => Quadric.C v * Quadric.D v ≠ 0
  let U := T.filter (fun v => ¬P v)
  have hu (v) (hv : v ∈ U) := hT v (mem_filter.mp hv).1
  have ht (v) (hv : v ∈ T.filter P) := hT v (mem_filter.mp hv).1
  have hr (v) (hv : v ∈ U.filter Q) := hu v (mem_filter.mp hv).1
  have hs (v) (hv : v ∈ U.filter (fun v => ¬Q v)) := hu v (mem_filter.mp hv).1
  have h₁ := regular hε hτ hN (T.filter P) Quadric.A Quadric.B Quadric.C Quadric.D Quadric.E
    (fun v hv => ht v hv _) (fun v hv => ht v hv _) (fun v hv => ht v hv _)
    (fun v hv => ht v hv _) (fun v hv => ht v hv _) (fun _ hv => (mem_filter.mp hv).2)
    equation (fun _ _ => Quadric.ext)
  have h₂ := regular hε hτ hN (U.filter Q) Quadric.C Quadric.B Quadric.A Quadric.E Quadric.D
    (fun v hv => hr v hv _) (fun v hv => hr v hv _) (fun v hv => hr v hv _)
    (fun v hv => hr v hv _) (fun v hv => hr v hv _) (fun _ hv => (mem_filter.mp hv).2)
    (fun v => by linarith [equation v])
    (fun _ _ hc hb ha he hd => Quadric.ext ha hb hc hd he)
  have h₃ := singular hε hN _ hs (fun _ hv => not_not.mp (mem_filter.mp (mem_filter.mp hv).1).2)
    (fun _ hv => not_not.mp (mem_filter.mp hv).2)
  have h₄ : (T.card : ℝ) = (T.filter P).card + (U.filter Q).card +
      ((U.filter fun v => ¬Q v).card : ℝ) := by
    rw [add_assoc,← Nat.cast_add,card_filter_add_card_filter_not,← Nat.cast_add]
    exact congrArg Nat.cast (card_filter_add_card_filter_not P).symm
  linarith

end RamifiedSiegelSeries.Spherical

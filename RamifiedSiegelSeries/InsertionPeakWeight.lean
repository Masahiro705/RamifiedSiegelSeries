module

public import RamifiedSiegelSeries.InsertionPeak

/-! # Delete the rightmost index at maximum depth -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset

variable {m e t : ℕ} {A : Fin (m+1) → ℕ}
variable {c : Config m} {i : Fin (m+1)}
variable (p : Params) (u : Fin (m+1) → ℂ)

private theorem tail_at :
    tailWeight p (put i c t e) t = tailWeight p c t := by
  unfold tailWeight
  congr 1
  apply prod_congr rfl
  intro l hl
  replace hl := mem_range.mp hl
  have he : (∃ j, (put i c t e).b j = l) ↔ ∃ j, c.b j = l := by
    constructor
    · rintro ⟨j, hj⟩
      cases j using Fin.succAboveCases i
      · rw [put_b] at hj; omega
      · exact ⟨_, (put_b' _).symm.trans hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨i.succAbove j, by simpa⟩
  unfold tailFactor
  rw [Fin.sum_univ_succAbove _ i]
  simp [he, show ¬ t+e ≤ l by omega]

private theorem old_row (hi : A i = e)
    (h : Admissible (A ∘ i.succAbove) t c ∧
      ∀ l, c.x t l ≤ e ∨ (c.x t l = e+1 ∧ l.val < i.val)) (j : Fin m) :
    row p A u (put i c t e) t (i.succAbove j) =
    row p (A ∘ i.succAbove) (u ∘ i.succAbove) c t j *
      (if j.castSucc < i then 1 else p.q ^ e) := by
  have hh := h.2 j
  have hn : ¬ J A (i.succAbove j) i (c.x t j) := by
    rcases hh with hx|⟨hx,hj⟩
    · simp [J,hi,Nat.sub_eq_zero_of_le hx]
    · have hl := (Fin.succAbove_lt_iff_castSucc_lt i j).mpr hj
      simp [J, hi, hl, hx]
  have hr : rho p A (put i c t e) t (i.succAbove j) i = 1 := by
    rcases hh with hx|⟨hx,hj⟩
    · simp [rho,hi]
      rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    · have hl := (Fin.succAbove_lt_iff_castSucc_lt i j).mpr hj
      simp [rho, hi, hl, hx]
  have hr' (k : Fin m) : rho p A (put i c t e) t (i.succAbove j) (i.succAbove k) =
      rho p (A ∘ i.succAbove) c t j k := by
    simp [rho, Fin.succAbove_lt_succAbove_iff]
  have hj' (k : Fin m) : J A (i.succAbove j) (i.succAbove k) (c.x t j) =
      J (A ∘ i.succAbove) j k (c.x t j) := by simp [J, Fin.succAbove_lt_succAbove_iff]
  have hf : fixed p A u (i.succAbove j) (c.x t j) =
      fixed p (A ∘ i.succAbove) (u ∘ i.succAbove) j (c.x t j) := by
    unfold fixed
    rw [Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
    simp [hn,hj']
  have hpt : point p A u (put i c t e) t (i.succAbove j) =
      point p (A ∘ i.succAbove) (u ∘ i.succAbove) c t j := by
    simp [point, hf, Fin.succAbove_lt_succAbove_iff]
  have hpair (k : Fin m) : pair p (put i c t e) t (i.succAbove j) (i.succAbove k) =
      pair p c t j k := by simp [pair, Fin.succAbove_lt_succAbove_iff]
  have hp : pair p (put i c t e) t (i.succAbove j) i =
      (if j.castSucc < i then 1 else p.q ^ e) := by
    by_cases hj : j.castSucc < i
    · simp [pair, Fin.lt_succAbove_iff_le_castSucc, hj, hj.not_ge]
    · have hx := hh.resolve_right (fun hk ↦ hj hk.2)
      have hb : c.b j ≠ t+e := by unfold Config.x at hx; omega
      simp [pair, Fin.lt_succAbove_iff_le_castSucc, hj, le_of_not_gt hj, hb, max_eq_right hx]
  unfold row
  rw [Fin.prod_univ_succAbove _ i]
  simp only [hpt, hpair, hp, hr, hr', put_x', mul_one]
  ac_rfl

private theorem cross (h : Admissible (A ∘ i.succAbove) t c ∧
      ∀ l, c.x t l ≤ e ∨ (c.x t l = e+1 ∧ l.val < i.val))
    (ha : Monotone A) (hA : ∀ j, A j ≤ e) (hi : A i = e) (j : Fin m) :
    (if J A i (i.succAbove j) (e+1) then p.g * u (i.succAbove j) else 1) *
      (pair p (put i c t e) t i (i.succAbove j) * rho p A (put i c t e) t i (i.succAbove j)) *
      (if j.castSucc < i then 1 else p.q ^ e) =
    if j.castSucc < i then before p u A e j else p.q ^ e := by
  have hh := h.2 j
  have hb : ¬ t+e < c.b j := by unfold Config.x at hh; omega
  have he : ¬ (t+e = c.b j ∧ i < i.succAbove (c.s j) ∧ i < i.succAbove (c.s j)) := by
    rintro ⟨he,hl,_⟩
    have hx : c.x t j = e+1 := by unfold Config.x; omega
    have hs := (at_maximum h.1 (fun l ↦ hA _) j hx).2
    rw [hs, Fin.lt_succAbove_iff_le_castSucc] at hl
    exact (not_le.mpr (hh.resolve_left (by omega)).2) hl
  have hmax : max (e+1) (c.x t j-1) = e+1 := max_eq_left (by omega)
  by_cases hj : j.castSucc < i
  · have hl := (Fin.succAbove_lt_iff_castSucc_lt i j).mpr hj
    have hk : A (i.succAbove j) < e+1 := by have := ha hl.le; omega
    simp only [and_self] at he
    simp [pair, rho, hb, he, hl, hl.not_gt, hl.ne', J, hl.ne, hk, hj, before, hmax]
    simp [Fin.succAbove_of_castSucc_lt i j hj]
  · have hl := (Fin.lt_succAbove_iff_le_castSucc i j).mpr (le_of_not_gt hj)
    have hk : e+1 ≤ A (i.succAbove j)+1+1 := by have := ha hl.le; omega
    simp [pair, rho, hl, hl.not_gt, hl.ne, J, hj, Nat.sub_eq_zero_of_le hk,
      not_lt.mpr (show e+1 ≤ A (i.succAbove j)+2 from hk)]

theorem weight_put_bounded (h : Admissible (A ∘ i.succAbove) t c ∧
      ∀ l, c.x t l ≤ e ∨ (c.x t l = e+1 ∧ l.val < i.val)) (hA : ∀ j, A j ≤ e) (ha : Monotone A) (hi : A i = e) :
    weight p A u (put i c t e) t =
      weight p (A ∘ i.succAbove) (u ∘ i.succAbove) c t * (p.pi * p.T * p.q) ^ (e+1) *
        V p (prior A e i) (u i) *
        ∏ j : Fin m, if j.castSucc < i then before p u A e j else p.q ^ e := by
  have hp : point p A u (put i c t e) t i =
      (∏ j, if J A i (i.succAbove j) (e+1) then p.g * u (i.succAbove j) else 1) *
        V p (prior A e i) (u i) := by
    have hk : (∑ j, if J A i j (e+1) then 1 else 0) = prior A e i := by
      rw [Fin.sum_univ_succAbove _ i, prior]
      simp only [show J A i i (e+1) = false by simp [J], Bool.false_eq_true, ite_false, zero_add]
      apply sum_congr rfl
      intro j _
      by_cases hj : j.castSucc < i
      · have hl := (Fin.succAbove_lt_iff_castSucc_lt i j).mpr hj
        have ht : A (i.succAbove j) < e+1 := by have := ha hl.le; omega
        simp [J, hl.ne, hl.not_gt, ht, hj]
        simp [Fin.succAbove_of_castSucc_lt i j hj]
      · have hl := (Fin.lt_succAbove_iff_le_castSucc i j).mpr (le_of_not_gt hj)
        have ht : e+1 ≤ A (i.succAbove j)+2 := by have := ha hl.le; omega
        simp [J, hl, not_lt.mpr ht, hj]
    simp only [point, put_s, put_x, ite_true, Nat.succ_ne_zero, ite_false, fixed, hk, hi,
      Nat.not_succ_le_self]
    rw [Fin.prod_univ_succAbove _ i]
    simp [show J A i i (e+1) = false by simp [J]]
  rw [weight, tail_at, Fin.prod_univ_succAbove _ i,
    prod_congr rfl (fun j _ ↦ old_row p u hi h j), prod_mul_distrib, row, put_x, hp,
    Fin.prod_univ_succAbove _ i]
  have hn : pair p (put i c t e) t i i * rho p A (put i c t e) t i i = 1 := by
    simp [pair, rho]
  rw [hn, one_mul, weight, prod_congr rfl (fun j _ ↦ (cross p u h ha hA hi j).symm),
    prod_mul_distrib]
  simp only [prod_mul_distrib]
  ring


theorem weight_put (h : c ∈ slice (A ∘ i.succAbove) t e i.val)
    (hA : ∀ j, A j ≤ e) (ha : Monotone A) (hi : A i = e) :
    weight p A u (put i c t e) t =
      weight p (A ∘ i.succAbove) (u ∘ i.succAbove) c t * (p.pi * p.T * p.q) ^ (e+1) *
        V p (prior A e i) (u i) *
        ∏ j : Fin m, if j.castSucc < i then before p u A e j else p.q ^ e :=
  weight_put_bounded p u ⟨(mem_slice.mp h).1,fun l =>
    ((mem_slice.mp h).2 l).imp_left fun he => he.trans_le (Nat.zero_le _)⟩ hA ha hi

end RamifiedSiegelSeries.Insertion.Peak

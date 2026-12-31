module

public import RamifiedSiegelSeries.InsertionSlice

/-! # Endpoints of the expansion by maximal depth -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset Polynomial
open scoped Classical

variable {m t e b : ℕ} {A : Fin m → ℕ} {c : Config m}

theorem top_const (ht : t ≤ m) (hh : ∀ i : Fin m, t ≤ i.val → A i = e) :
    top A t + t * (e+1) = m * (e+1) := by
  induction m with
  | zero => simp [Nat.eq_zero_of_le_zero ht, top]
  | succ m ih =>
    by_cases h : t ≤ m
    · have he := ih (A := fun i ↦ A i.castSucc) h (fun i ↦ hh i.castSucc)
      unfold top at *
      rw [Fin.sum_univ_castSucc, Nat.succ_mul, add_right_comm]
      simp only [Fin.val_last, Fin.val_castSucc, h.not_gt, ite_false, hh (Fin.last m) h,
        he]
    · have he : t = m+1 := by omega
      simp [he, top]
      exact fun i ↦ Nat.le_of_lt_succ i.isLt

private theorem sat_iff (hc : Admissible A t c) (ht : t ≤ m)
    (hA : ∀ i, A i ≤ e) (hh : ∀ i : Fin m, t ≤ i.val → A i = e) :
    top A t = level c t ↔
      ∀ i, c.x t i = 0 ∨ (c.x t i = e+1 ∧ i.val < m) := by
  have hb (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :
      c.x t i + (if c.b i < t then 1 else 0) * (e+1) ≤ e+1 := by
    have := hc.bound i
    have := hA i
    unfold Config.x at *
    split <;> simp <;> omega
  have h := sum_eq_sum_iff_of_le hb
  rw [sum_add_distrib, ← sum_mul, hc.tail, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← top_const ht hh, add_left_inj, eq_comm] at h
  rw [level, h]
  simp only [mem_univ, forall_const, Fin.is_lt, and_true]
  apply forall_congr'
  intro i
  unfold Config.x
  split <;> simp <;> omega

/-- Saturation forces every active coordinate to have depth exactly e+1. -/
theorem coeff_slice (p : Params) (u : Fin m → ℂ) (ht : t ≤ m)
    (hA : ∀ i, A i ≤ e) (hh : ∀ i : Fin m, t ≤ i.val → A i = e) :
    (poly p u A t).coeff (top A t) =
      ∑ c ∈ slice A t e m, weight {p with T := 1} A u c t := by
  rw [poly, finsetSum_coeff, slice, sum_filter]
  apply sum_congr rfl
  intro c hc
  rw [coeff_C_mul_X_pow]
  exact if_congr (sat_iff (mem_domain.mp hc) ht hA hh) rfl rfl

private theorem full_zero (hc : Admissible A m c) (i : Fin m) : c.x m i = 0 := by
  have h := level_upper hc (R := (∑ j, (A j + 1))) (fun j ↦
    ⟨fun _ ↦ single_le_sum (f := fun l ↦ A l + 1) (fun l _ ↦ Nat.zero_le _) (mem_univ j),
     fun hj ↦ (j.isLt.not_ge hj).elim⟩) le_rfl
  have hi : c.x m i ≤ level c m :=
    single_le_sum (f := c.x m) (fun l _ ↦ Nat.zero_le _) (mem_univ i)
  simpa [top] using hi.trans h

/-- With all indices in the tail the weight and domain are independent of the input. -/
theorem slice_full (p : Params) (u : Fin m → ℂ) :
    (∑ c ∈ slice A m e b, weight {p with T := 1} A u c m) =
      (poly p (fun _ : Fin m ↦ 0) (fun _ ↦ 0) m).coeff 0 := by
  have hset : slice A m e b = domain (fun _ : Fin m ↦ 0) m := by
    ext c
    rw [mem_slice, mem_domain]
    constructor
    · rintro ⟨hc, _⟩
      exact ⟨hc.invol, hc.stable, hc.tail, hc.packed, fun i ↦ by simp [full_zero hc],
        fun i _ ↦ by simp [full_zero hc]⟩
    · intro hc
      exact ⟨⟨hc.invol, hc.stable, hc.tail, hc.packed, fun i ↦ by simp [full_zero hc],
        fun i _ ↦ by simp [full_zero hc]⟩, fun i ↦ .inl (full_zero hc i)⟩
  rw [hset, poly, finsetSum_coeff]
  apply sum_congr rfl
  intro c hc
  rw [coeff_C_mul_X_pow]
  simp [level, weight, row, point, rho, full_zero (mem_domain.mp hc)]

/-- Below the run of tied maxima the initial slice contains only full tails. -/
theorem slice_base (p : Params) (u : Fin m → ℂ) (ht : t ≤ m)
    (hb : ∀ i : Fin m, i.val < b → A i < e) :
    (∑ c ∈ slice A t e b, weight {p with T := 1} A u c t) =
      if m=t then (poly p (fun _ : Fin t ↦ 0) (fun _ ↦ 0) t).coeff 0 else 0 := by
  split
  · subst t
    exact slice_full p u
  · rename_i hne
    apply sum_eq_zero
    intro c hc
    obtain ⟨ha, hx⟩ := mem_slice.mp hc
    have hz (i : Fin m) : c.x t i = 0 := by
      rcases hx i with h|⟨he,hi⟩
      · exact h
      · have := ha.bound i
        have := hb i hi
        omega
    have h := level_lower ha
    simp only [level, hz, sum_const_zero] at h
    omega

end RamifiedSiegelSeries.Insertion.Peak

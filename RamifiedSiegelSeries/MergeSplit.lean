module

public import RamifiedSiegelSeries.InsertionSplit

/-! # Splitting the merged block of depth e+1 by its cardinality -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset
open scoped Classical

variable {m t e j k : ℕ} {A : Fin m → ℕ} {c : Config m}

def merge (A : Fin m → ℕ) (t e j k : ℕ) : Finset (Config m) :=
  (domain A t).filter fun c =>
    (∀ l, c.x t l ≤ e ∨ (c.x t l = e+1 ∧ l.val < j)) ∧
    (∑ l, if c.x t l = e+1 then 1 else 0) = k

@[simp] theorem mem_merge :
    c ∈ merge A t e j k ↔ Admissible A t c ∧
      (∀ l, c.x t l ≤ e ∨ (c.x t l = e+1 ∧ l.val < j)) ∧
      (∑ l, if c.x t l = e+1 then 1 else 0) = k := by
  simp [merge]

theorem merge_zero (A : Fin m → ℕ) (t e j : ℕ) :
    merge A t e j 0 = (domain A t).filter fun c => ∀ l, c.x t l ≤ e := by
  ext C
  simp only [mem_merge, mem_filter, mem_domain]
  constructor
  · rintro ⟨ha,hx,hs⟩
    refine ⟨ha,fun l => ?_⟩
    have hl : (if C.x t l = e+1 then 1 else 0) ≤ 0 := by
      exact (single_le_sum (f := fun i => if C.x t i = e+1 then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ l)).trans_eq hs
    have := hx l
    split at hl <;> omega
  · rintro ⟨ha,hx⟩
    exact ⟨ha,fun l => Or.inl (hx l),sum_eq_zero fun l _ => ite_eq_right
      (by have := hx l; omega)⟩

theorem merge_empty (hA : ∀ i, i.val < j → A i < e) : merge A t e j (k+1) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro C hc
  obtain ⟨ha,hx,hs⟩ := mem_merge.mp hc
  have he (i : Fin m) : C.x t i ≠ e+1 := by
    rcases hx i with hi | ⟨hi,hj⟩
    · omega
    have := hA i hj
    have := ha.bound i
    omega
  simp [he] at hs

variable {B : Fin (m+1) → ℕ} {i : Fin (m+1)}

private theorem cut_merge (i : Fin (m+1)) (l : Fin m) :
    (i.succAbove l).val < i.val+1 ↔ l.val < i.val := by
  have hn := i.succAbove_ne l
  have hl := Fin.succAbove_lt_iff_castSucc_lt i l
  have hval : l.castSucc.val = l.val := rfl
  omega

theorem put_mem_merge (hi : B i = e) :
    put i c t e ∈ merge B t e (i.val+1) (k+1) ↔
      c ∈ merge (B ∘ i.succAbove) t e i.val k := by
  rw [mem_merge, mem_merge, admissible_put hi, Fin.sum_univ_succAbove _ i]
  simp only [put_x, put_x', ite_true, Nat.add_comm 1, Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨ha,hx,hs⟩
    exact ⟨ha,fun l => by simpa only [put_x', cut_merge] using hx (i.succAbove l),hs⟩
  · rintro ⟨ha,hx,hs⟩
    refine ⟨ha,fun l => ?_,hs⟩
    cases l using Fin.succAboveCases i
    · simp
    · rename_i l; simpa only [put_x', cut_merge] using hx l

/-- Choose whether i belongs to the merged block. The lower depths
are unaffected by the deletion of a maximal fixed point. -/
theorem split_merge {A : Fin (m+1) → ℕ} (hA : ∀ l, A l ≤ e) (hi : A i = e)
    (f : Config (m+1) → ℂ) :
    (∑ C ∈ merge A t e (i.val+1) (k+1), f C) = (∑ C ∈ merge A t e i.val (k+1), f C) +
      ∑ c ∈ merge (A ∘ i.succAbove) t e i.val k, f (put i c t e) := by
  have he : ((merge A t e (i.val+1) (k+1)).filter fun C => C.x t i ≤ e) =
      merge A t e i.val (k+1) := by
    ext C
    simp only [mem_filter, mem_merge]
    constructor
    · rintro ⟨⟨hc,hx,hs⟩,hz⟩
      refine ⟨hc,fun l => ?_,hs⟩
      by_cases hj : l = i
      · subst l; exact Or.inl hz
      have := hx l
      omega
    · rintro ⟨hc,hx,hs⟩
      exact ⟨⟨hc,fun l => by have := hx l; omega,hs⟩,by have := hx i; omega⟩
  rw [← sum_filter_add_sum_filter_not _ (fun C => C.x t i ≤ e), he]
  congr 1
  symm
  apply sum_bij (fun c _ => put i c t e)
  · exact fun c hc => mem_filter.mpr ⟨(put_mem_merge hi).mpr hc,by simp⟩
  · intro c _ d _ hd
    apply Config.ext <;> funext l
    · simpa using congrArg (fun C => C.s (i.succAbove l)) hd
    · simpa using congrArg (fun C => C.b (i.succAbove l)) hd
  · intro C hC
    obtain ⟨hc,hn⟩ := mem_filter.mp hC
    obtain ⟨ha,hx,_⟩ := mem_merge.mp hc
    obtain ⟨c,rfl⟩ := delete_peak ha hA ((hx i).resolve_left hn).1
    exact ⟨c,(put_mem_merge hi).mp hc,rfl⟩
  · exact fun _ _ => rfl

end RamifiedSiegelSeries.Insertion.Peak

module

public import RamifiedSiegelSeries.InsertionSlice

/-! # Splitting a peak slice at its final permitted active index -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset
open scoped Classical

variable {m t e : ℕ} {A : Fin (m+1) → ℕ} {i : Fin (m+1)} {c : Config m}

theorem admissible_put (hi : A i = e) :
    Admissible A t (put i c t e) ↔ Admissible (A ∘ i.succAbove) t c := by
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · simpa using h.invol (i.succAbove j)
    · simpa using h.stable (i.succAbove j)
    · have ht := h.tail
      rw [Fin.sum_univ_succAbove _ i] at ht
      simpa using ht
    · intro j hj l hl
      obtain ⟨k, hk⟩ := h.packed (i.succAbove j) (by simpa) l (by simpa)
      cases k using Fin.succAboveCases i
      · rw [put_b] at hk; omega
      · exact ⟨_, (put_b' _).symm.trans hk⟩
    · simpa using h.bound (i.succAbove j)
    · simpa using h.strict (i.succAbove j) (by simp [Fin.succAbove_lt_succAbove_iff,hj])
  · intro h
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · cases j using Fin.succAboveCases i <;> simp [h.invol _]
    · cases j using Fin.succAboveCases i <;> simp [h.stable]
    · rw [Fin.sum_univ_succAbove _ i]; simpa using h.tail
    · intro j
      cases j using Fin.succAboveCases i
      · simp
      · rename_i j
        simp only [put_b']
        intro hj l hl
        obtain ⟨k,hk⟩ := h.packed j hj l hl
        exact ⟨i.succAbove k, by simpa⟩
    · cases j using Fin.succAboveCases i
      · simp [hi]
      · rename_i k; simpa using h.bound k
    · cases j using Fin.succAboveCases i
      · simp
      · rename_i k; simpa [Fin.succAbove_lt_succAbove_iff] using h.strict k

private theorem cut_iff (i : Fin (m+1)) (j : Fin m) :
    (i.succAbove j).val < i.val+1 ↔ j.val < i.val := by
  have hn := i.succAbove_ne j
  have hl := Fin.succAbove_lt_iff_castSucc_lt i j
  have hval : j.castSucc.val = j.val := rfl
  omega

theorem put_mem (hi : A i = e) :
    put i c t e ∈ slice A t e (i.val+1) ↔ c ∈ slice (A ∘ i.succAbove) t e i.val := by
  rw [mem_slice, mem_slice, admissible_put hi]
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨h,fun j ↦ by simpa only [put_x', cut_iff] using hc (i.succAbove j)⟩
  · rintro ⟨h,hc⟩
    refine ⟨h,fun j ↦ ?_⟩
    cases j using Fin.succAboveCases i
    · simp
    · rename_i k; simpa only [put_x', cut_iff] using hc k

theorem delete_peak {C : Config (m+1)} (h : Admissible A t C) (hA : ∀ j, A j ≤ e)
    (hi : C.x t i = e+1) : ∃ c, put i c t e = C := by
  have hs := (at_maximum h hA i hi).2
  have hn (j : Fin m) : C.s (i.succAbove j) ≠ i := by
    intro hk
    exact i.succAbove_ne j (h.invol.injective (hk.trans hs.symm))
  choose s hS using fun j ↦ Fin.exists_succAbove_eq (hn j)
  refine ⟨⟨s,fun j ↦ C.b (i.succAbove j)⟩,?_⟩
  apply Config.ext <;> funext j <;> cases j using Fin.succAboveCases i
  · exact put_s.trans hs.symm
  · exact (put_s' _).trans (hS _)
  · rw [put_b]; unfold Config.x at hi; omega
  · exact put_b' _

/-- Disjoint split at i. In the active branch the maximal depth makes i
a fixed point, so deleting just i preserves all earlier labels. -/
theorem split_slice (hA : ∀ l, A l ≤ e) (hi : A i = e) (f : Config (m+1) → ℂ) :
    (∑ C ∈ slice A t e (i.val+1), f C) = (∑ C ∈ slice A t e i.val, f C) +
      ∑ c ∈ slice (A ∘ i.succAbove) t e i.val, f (put i c t e) := by
  have he : ((slice A t e (i.val+1)).filter fun C ↦ C.x t i = 0) = slice A t e i.val := by
    ext C
    simp only [mem_filter, mem_slice]
    constructor
    · rintro ⟨⟨hc,hx⟩,hz⟩
      refine ⟨hc,fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst j; exact Or.inl hz
      have := hx j
      omega
    · rintro ⟨hc,hx⟩
      exact ⟨⟨hc,fun j ↦ by have := hx j; omega⟩,by have := hx i; omega⟩
  rw [← sum_filter_add_sum_filter_not _ (fun C ↦ C.x t i = 0), he]
  congr 1
  symm
  apply sum_bij (fun c _ ↦ put i c t e)
  · exact fun c hc ↦ mem_filter.mpr ⟨(put_mem hi).mpr hc,by simp⟩
  · intro c _ d _ hd
    apply Config.ext <;> funext k
    · simpa using congrArg (fun C ↦ C.s (i.succAbove k)) hd
    · simpa using congrArg (fun C ↦ C.b (i.succAbove k)) hd
  · intro C hC
    obtain ⟨hc,hn⟩ := mem_filter.mp hC
    obtain ⟨ha,hx⟩ := mem_slice.mp hc
    obtain ⟨c,rfl⟩ := delete_peak ha hA ((hx i).resolve_left hn).1
    exact ⟨c,(put_mem hi).mp hc,rfl⟩
  · exact fun _ _ ↦ rfl

end RamifiedSiegelSeries.Insertion.Peak

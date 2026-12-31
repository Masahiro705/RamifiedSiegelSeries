module

public import RamifiedSiegelSeries.Insertion
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Induction by lowering a maximal valuation

In a weakly increasing list, lowering the last entry may create inversions
of size one. Allowing such inversions throughout gives a class of lists closed
under both branches of the insertion recurrence. Before each reduction, the
rightmost maximum travels to the end by exchanges of pairs `(e+1,e)`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset
open scoped Classical

variable {n : ℕ}

/-- Earlier valuations may exceed later ones by at most one. -/
def AlmostMonotone (A : Fin n → ℕ) : Prop :=
  ∀ i j, i < j → A i ≤ A j + 1

theorem almostMonotone_of_monotone {A : Fin n → ℕ} (h : Monotone A) : AlmostMonotone A :=
  fun _ _ hij => (h hij.le).trans (Nat.le_succ _)

variable (R : ∀ {n : ℕ}, (Fin n → ℕ) → Prop)
    (swap : ∀ {m e : ℕ} (A : Fin m → ℕ) (a b : Fin m), a.val + 1 = b.val →
      A a = e+1 → A b = e → (∀ i, A i ≤ e+1) → R (A ∘ Equiv.swap a b) → R A)

include swap

private theorem move_maximum {e fuel : ℕ}
    (last : ∀ (A : Fin (n+1) → ℕ), AlmostMonotone A → (∑ i, A i) ≤ fuel →
      (∀ i, A i ≤ e+1) → A (Fin.last n) = e+1 → R A)
    (distance : ℕ) (A : Fin (n+1) → ℕ) (a : Fin (n+1)) (hA : AlmostMonotone A)
    (hs : (∑ i, A i) ≤ fuel) (hm : ∀ i, A i ≤ e+1)
    (ha : A a = e+1) (hr : ∀ j, a < j → A j < e+1) (hd : n-a.val ≤ distance) :
    R A := by
  have hl : (Fin.last n).val = n := rfl
  induction distance generalizing A a with
  | zero =>
    exact last A hA hs hm (by rw [show Fin.last n = a by omega,ha])
  | succ distance ih =>
    by_cases h : a = Fin.last n
    · exact last A hA hs hm (h ▸ ha)
    let b : Fin (n+1) := ⟨a.val+1, by omega⟩
    have hab : a.val + 1 = b.val := rfl
    have hab' : a < b := by omega
    have hb : A b = e := by
      have := hA a b hab'
      have := hr b hab'
      omega
    apply swap A a b hab ha hb hm
    apply ih (A ∘ Equiv.swap a b) b
    · intro i j hij
      by_cases hj : j < a
      · simp only [Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (show i ≠ a by omega) (show i ≠ b by omega),
          Equiv.swap_apply_of_ne_of_ne (show j ≠ a by omega) (show j ≠ b by omega)]
        exact hA i j hij
      · apply (hm _).trans
        have hj' : a ≤ Equiv.swap a b j := by
          by_cases hja : j = a
          · rw [hja,Equiv.swap_apply_left]; exact hab'.le
          by_cases hjb : j = b
          · rw [hjb,Equiv.swap_apply_right]
          rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
          exact le_of_not_gt hj
        rw [Function.comp_apply, ← ha]
        rcases hj'.eq_or_lt with he | hl
        · rw [← he]; omega
        exact hA _ _ hl
    · simpa only [Function.comp_apply, Equiv.sum_comp] using
        ((Equiv.sum_comp (Equiv.swap a b) A).trans_le hs)
    · exact fun j => hm _
    · rw [Function.comp_apply,Equiv.swap_apply_right,ha]
    · intro j hj
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (show j ≠ a by omega) hj.ne']
      exact hr j (hab'.trans hj)
    · omega

theorem valuation_induction
    (zero : ∀ m, @R m 0)
    (raise : ∀ {m e : ℕ} (B : Fin m → ℕ), (∀ i, B i ≤ e+1) →
      R B → R (extend B e) → R (extend B (e+1)))
    (A : Fin n → ℕ) (hA : AlmostMonotone A) : R A := by
  suffices ∀ fuel, (∑ i, A i) ≤ fuel → R A from this _ le_rfl
  intro fuel
  induction fuel generalizing n with
  | zero =>
    intro hs
    have he : A = 0 := funext fun i =>
      Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hs)
    rw [he]
    exact zero _
  | succ fuel ih =>
    intro hs
    by_cases h : A = 0
    · rw [h]; exact zero _
    cases n with
    | zero =>
      exact (h (funext fun i => Fin.elim0 i)).elim
    | succ n =>
      let S := univ.filter fun i => ∀ j, A j ≤ A i
      have hn : S.Nonempty := by
        obtain ⟨i,_,hi⟩ := exists_max_image univ A univ_nonempty
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun j => hi j (mem_univ _)⟩⟩
      let a := S.max' hn
      have ha : ∀ i, A i ≤ A a := (mem_filter.mp (max'_mem S hn)).2
      obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (show A a ≠ 0 from
        fun hz => h (funext fun i => Nat.eq_zero_of_le_zero ((ha i).trans_eq hz)))
      change A a = e+1 at he
      have hr (j) (hj : a < j) : A j < e+1 := by
        rw [← he]
        exact lt_of_not_ge fun hb => hj.not_ge (le_max' S j
          (mem_filter.mpr ⟨mem_univ _, fun i => (ha i).trans hb⟩))
      refine move_maximum @R swap ?_ n A a hA hs (fun i => (ha i).trans_eq he) he hr (by omega)
      intro D hD ht hm hd
      let B : Fin n → ℕ := fun i => D i.castSucc
      have hb : ∀ i, B i ≤ e+1 := fun i => hm _
      have ho : AlmostMonotone B := fun i j hij =>
        hD i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have heq : D = extend B (e+1) := by
        funext i
        cases i using Fin.lastCases <;> simp [hd,B]
      have hs' : (∑ i, B i) + (e+1) ≤ fuel+1 := by
        rwa [Fin.sum_univ_castSucc,hd] at ht
      rw [heq]
      apply raise B hb
      · exact ih B ho (by omega)
      · apply ih
        · intro i j hij
          cases j using Fin.lastCases with
          | last =>
            cases i using Fin.lastCases with
            | last => exact (lt_irrefl _ hij).elim
            | cast i => simpa using hb i
          | cast j =>
            cases i using Fin.lastCases with
            | last => exact ((Fin.castSucc_lt_last _).not_gt hij).elim
            | cast i => simpa using ho i j (Fin.castSucc_lt_castSucc_iff.mp hij)
        · rw [Fin.sum_univ_castSucc]
          simp only [extend_old,extend_last]
          omega

end RamifiedSiegelSeries.Insertion

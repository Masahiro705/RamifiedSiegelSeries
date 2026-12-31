module

public import RamifiedSiegelSeries.InsertionPeakWeight
public import RamifiedSiegelSeries.InsertionSliceBounds
public import RamifiedSiegelSeries.InsertionSplit

/-! # Sum of the configurations at the degree bound

Induct on the number of available maximal indices. Deleting the last
chosen index preserves all earlier coordinates. The cost of deletion only
depends on their prefix and the number of surviving active indices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset Polynomial Cancellation

variable {m t e b j : ℕ} {a : ℕ → ℕ} {v : ℕ → ℂ} (p : Params)

theorem prior_eq {A : Fin (m+1) → ℕ} {i : Fin (m+1)}
    (h : ∀ l, l.val < i.val → A l = a l.val) :
    prior A e i = count a e i.val := by
  trans ∑ l : Fin m with l.castSucc < i, if (e+1-A l.castSucc)%2 = 1 then 1 else 0
  · rw [sum_filter, prior]
    apply sum_congr rfl
    intro l _
    split_ifs <;> simp_all
  apply sum_bij (fun l _ ↦ l.val)
  · exact fun l hl ↦ mem_range.mpr (mem_filter.mp hl).2
  · exact fun _ _ _ _ he ↦ Fin.ext he
  · intro l hl
    have hn := mem_range.mp hl
    exact ⟨⟨l, by omega⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
  · intro l hl
    rw [h l.castSucc (mem_filter.mp hl).2]
    rfl

theorem before_eq {A : Fin (m+1) → ℕ} {i : Fin (m+1)} {u : Fin (m+1) → ℂ}
    (h : ∀ l, l.val < i.val → A l = a l.val ∧ u l = v l.val) :
    (∏ l : Fin m, if l.castSucc < i then before p u A e l else p.q ^ e) =
    (p.q ^ e) ^ m * ∏ l ∈ range i.val, atom p a v e l := by
  have hr : (∏ l : Fin m with l.castSucc < i, atom p a v e l.val) =
      ∏ l ∈ range i.val, atom p a v e l := by
    apply prod_bij (fun l _ ↦ l.val)
    · exact fun l hl ↦ mem_range.mpr (mem_filter.mp hl).2
    · exact fun _ _ _ _ he ↦ Fin.ext he
    · intro l hl
      have hn := mem_range.mp hl
      exact ⟨⟨l, by omega⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
    · exact fun _ _ ↦ rfl
  rw [← hr, prod_filter, show (p.q ^ e) ^ m = ∏ _ : Fin m, p.q ^ e by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  split
  · rename_i hl
    obtain ⟨hx,hy⟩ := h l.castSucc hl
    rw [before, hx, hy, atom, pow_succ]
    simp only [Fin.val_castSucc]
    ring
  · rw [mul_one]

theorem put_factor {A : Fin (m+1) → ℕ} {i : Fin (m+1)} {u : Fin (m+1) → ℂ}
    {c : Config m} (hc : c ∈ slice (A ∘ i.succAbove) t e i.val)
    (hA : ∀ l, A l ≤ e) (ha : Monotone A) (hi : A i = e) (ht : t ≤ m)
    (h : ∀ l, l.val ≤ i.val → A l = a l.val ∧ u l = v l.val) :
    weight {p with T := 1} A u (put i c t e) t =
      weight {p with T := 1} (A ∘ i.succAbove) (u ∘ i.succAbove) c t *
        (p.q^e)^(m-t) * factor p a v e t i.val := by
  rw [weight_put _ _ hc hA ha hi, before_eq _ (fun l hl ↦ h l hl.le),
    prior_eq (fun l hl ↦ (h l hl.le).1), (h i le_rfl).2]
  have he : (p.q ^ e) ^ m = (p.q ^ e) ^ (m-t) * (p.q ^ e) ^ t := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  simp only [factor, Params.q, atom, V, L, mul_one]
  unfold Params.q at he
  rw [he]
  ring

/-- One factor q^e for each pair of chosen positions. -/
def correction (p : Params) (e k : ℕ) : ℂ := (p.q^e) ^ (∑ l ∈ range k, l)

def base (p : Params) (t : ℕ) : ℂ :=
  (poly p (fun _ : Fin t ↦ 0) (fun _ ↦ 0) t).coeff 0

theorem sum_formula (A : Fin m → ℕ) (u : Fin m → ℂ)
    (ht : t ≤ m) (hj : b+j ≤ m)
    (ha : Monotone A) (hA : ∀ i, A i ≤ e)
    (hb : ∀ i, i.val < b → A i < e)
    (he : ∀ i, b ≤ i.val → A i = e)
    (h : ∀ i, i.val < b+j → A i = a i.val ∧ u i = v i.val) :
    (∑ c ∈ slice A t e (b+j), weight {p with T := 1} A u c t) =
    base p t * correction p e (m-t) *
      (run (fun l ↦ factor p a v e t (b+l)) j).coeff (m-t) := by
  induction j generalizing m with
  | zero =>
    rw [Nat.add_zero, slice_base p u ht hb]
    by_cases hm : m=t
    · subst m
      simp [run, correction, base]
    · have hn : m-t ≠ 0 := by omega
      simp [hm, run, Polynomial.coeff_one, hn]
  | succ j ih =>
    by_cases hm : m=t
    · subst m
      rw [slice_full]
      have hzero (u : ℕ → ℂ) (r : ℕ) : (run u r).coeff 0 = 1 := by
        induction r with
        | zero => simp [run]
        | succ r hr =>
          rw [show run u (r+1) = run u r * lin (u r) from prod_range_succ _ _, lin_zero, hr]
      simp only [Nat.sub_self, hzero, correction, range_zero, sum_empty, pow_zero, mul_one, base]
    cases m with
    | zero => omega
    | succ m =>
      let i : Fin (m+1) := ⟨b+j, by omega⟩
      have hi : i.val = b+j := rfl
      have ht' : t ≤ m := by omega
      have hk : b ≤ i.val := by omega
      have hao : Monotone (A ∘ i.succAbove) := ha.comp (Fin.strictMono_succAbove i).monotone
      have hlo (l : Fin m) (hl : l.val < b+j) : i.succAbove l = l.castSucc :=
        Fin.succAbove_of_castSucc_lt i l hl
      have hb' : ∀ l : Fin m, l.val < b → (A ∘ i.succAbove) l < e := by
        intro l hl
        rw [Function.comp_apply, hlo l (by omega)]
        exact hb _ hl
      have he' : ∀ l : Fin m, b ≤ l.val → (A ∘ i.succAbove) l = e := by
        intro l hl
        apply he
        by_cases hx : l.val < b+j
        · rw [hlo l hx]; exact hl
        · have hh := (Fin.lt_succAbove_iff_le_castSucc i l).mpr (show i.val ≤ l.val by omega)
          omega
      have h' : ∀ l : Fin m, l.val < b+j →
          (A ∘ i.succAbove) l = a l.val ∧ (u ∘ i.succAbove) l = v l.val := by
        intro l hl
        rw [Function.comp_apply, Function.comp_apply, hlo l hl]
        exact h l.castSucc (show l.val < _ by omega)
      have hstep := ih (A ∘ i.succAbove) (u ∘ i.succAbove) ht' (by omega) hao
        (fun l ↦ hA _) hb' he' h'
      have horig := ih A u ht (by omega) ha hA hb he (fun l hl ↦ h l (by omega))
      have hs := split_slice (t := t) hA (he i hk)
        (fun c ↦ weight {p with T := 1} A u c t)
      rw [hi] at hs
      rw [← Nat.add_assoc b j 1, hs, horig,
        sum_congr rfl (fun c hc ↦ put_factor p hc hA ha (he i hk) ht'
          (fun l hl ↦ h l (by omega))), ← sum_mul, ← sum_mul, hstep, hi]
      let g := fun l ↦ factor p a v e t (b+l)
      rw [show run g (j+1) = run g j * lin (g j) from prod_range_succ _ _,
        show m+1-t = (m-t)+1 by omega, lin_coeff, correction, correction, sum_range_succ, pow_add]
      dsimp only [g]
      ring

end RamifiedSiegelSeries.Insertion.Peak

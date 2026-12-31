module

public import RamifiedSiegelSeries.MarkedBounds
public import RamifiedSiegelSeries.MarkedStep
public import RamifiedSiegelSeries.InsertionDegree

/-!
# Restoring exponents above the tied run

The threshold may be chosen below the lower of the old last exponent and
the cut. Lowering the last exponent then decreases its excess by one,
while the other branch of the one-step formula attains the desired index
with a nonzero multiplier.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Sharp
open Finset Polynomial Insertion
open scoped Classical

variable {n r e h E c : ℕ}

private theorem top_threshold (A : Fin (n+1) → ℕ) (t : Fin (n+1))
    (hl : ∀ i, i < t → A i ≤ c) (hh : ∀ i, t ≤ i → c ≤ A i) :
    top A t.val = (c+1) * (n+1-t.val) + excess c A := by
  have he : (∑ i : Fin (n+1), if t ≤ i then c+1 else 0) = (c+1) * (n+1-t.val) := by
    rw [← sum_filter, show univ.filter (fun i ↦ t ≤ i) = Ici t by ext; simp,
      sum_const, Fin.card_Ici, smul_eq_mul, Nat.mul_comm]
  rw [top, ← he, excess, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_or_ge i t with hi|hi
  · rw [ite_eq_left (show i.val < t.val from hi), ite_eq_right hi.not_ge,
      Nat.sub_eq_zero_of_le (hl i hi), zero_add]
  · rw [ite_eq_right (show ¬ i.val < t.val from hi.not_gt), ite_eq_left hi]
    have := hh i hi
    omega

private theorem lowered_lt (A : Fin (n+1) → ℕ) (t : Fin (n+1))
    (hl : ∀ i, i < t → A i ≤ c) (hh : ∀ i, t ≤ i → c ≤ A i)
    (hE : A (Fin.last n) = E+1) (hc : c ≤ E) :
    (c+1) * (n+1-t.val) + excess c (Function.update A (Fin.last n) E) <
      top A t.val := by
  rw [top_threshold A t hl hh, Nat.add_lt_add_iff_left, excess, excess,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i ↦ A i-c)]
  simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_lt_last _).ne,
    hE, Nat.add_lt_add_iff_left]
  omega

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)] {z : ℂ}

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))

include hp ht hω hz

private theorem higher_last {A : Fin (n+1) → ℕ} {α : Fin (n+1) → O}
    (t : Fin (n+1)) (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ E+1)
    (hl : ∀ i, i < t → A i ≤ c) (hh : ∀ i, t ≤ i → c ≤ A i)
    (hE : A (Fin.last n) = E+1) (hc : c ≤ E) (Z : Prop)
    (H : ∃ x, Marked hψ ω (A ∘ Fin.castSucc) (α ∘ Fin.castSucc) (E+1)
      t (top (A ∘ Fin.castSucc) t.val) x ∧ (x=0 ↔ Z)) :
    ∃ x, Marked hψ ω A α (E+1) t.castSucc (top A t.val) x ∧ (x=0 ↔ Z) := by
  have hd : top A t.val = top (A ∘ Fin.castSucc) t.val + (E+2) := by
    unfold top
    rw [Fin.sum_univ_castSucc]
    simp [hE, Nat.le_of_lt_succ t.isLt]
  have hdec := lowered_lt A t hl hh hE hc
  rw [hd] at hdec ⊢
  have hm' (i) : Function.update A (Fin.last n) E i ≤ E+1 := by
    by_cases hi : i = Fin.last n
    · simp [hi]
    · rw [Function.update_of_ne hi]; exact hm i
  have hzero := marked_zero (ω := ω) (t := t.castSucc) hp ht hψ hα hm'
    (hc.trans (Nat.le_succ E)) hdec
  obtain ⟨x,hx,he⟩ := H
  have hs := marked_step hp ht hψ hω hz (y := x) hα hm hE hzero
    (by simpa only [Fin.succAbove_last] using hx)
  obtain ⟨L,hL,hdeg,hcoeff,_⟩ := step_degree hp ht hψ hω hz (e := E)
    (β := α ∘ (Fin.last n).succAbove) (B := A ∘ (Fin.last n).succAbove)
    (fun i ↦ hα _) (hα (Fin.last n)) (fun i ↦ hm _)
  rw [zero_add, ← hcoeff] at hs
  refine ⟨_, hs, ?_⟩
  have hn : L.coeff (E+2) ≠ 0 := by
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hL
  rw [mul_eq_zero, or_iff_right hn, he]

private theorem higher_aux {t : Fin (n+1)} (a : ℕ → ℕ) (u : ℕ → O)
    (hα : ∀ i < n, IsUnit (u i)) (hm : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (hr : r ≤ n) (hl : t.val ≤ r) (he : ∀ i < r, a i ≤ e)
    (hh : ∀ i, r ≤ i → i < n → e < a i)
    (Z : Prop) (H : ∃ x, Marked hψ ω (fun i : Fin r ↦ a i.val) (fun i ↦ u i.val) e
      (⟨t.val, by omega⟩ : Fin (r+1)) (top (fun i : Fin r ↦ a i.val) t.val) x ∧ (x=0 ↔ Z))
    (heh : e ≤ h) (hb : ∀ i < n, a i ≤ h) :
    ∃ x, Marked hψ ω (fun i : Fin n ↦ a i.val) (fun i ↦ u i.val) h t
      (top (fun i : Fin n ↦ a i.val) t.val) x ∧ (x=0 ↔ Z) := by
  induction n generalizing h with
  | zero =>
    have hr' : r = 0 := by omega
    subst r
    obtain ⟨x,hx,hZ⟩ := H
    exact ⟨x, marked_raise hp ht hψ (fun i ↦ hα _ i.isLt) (fun i ↦ he _ i.isLt) heh hx, hZ⟩
  | succ n ih =>
    by_cases hr' : r = n+1
    · subst r
      obtain ⟨x,hx,hZ⟩ := H
      exact ⟨x, marked_raise hp ht hψ (fun i ↦ hα _ i.isLt) (fun i ↦ he _ i.isLt) heh hx, hZ⟩
    have hrn : r ≤ n := by omega
    let s : Fin (n+1) := ⟨t.val, by omega⟩
    let A := fun i : Fin (n+1) ↦ a i.val
    let α := fun i : Fin (n+1) ↦ u i.val
    have hn : e < a n := hh n hrn (by omega)
    obtain ⟨E,hE⟩ : ∃ E, a n = E+1 := ⟨a n-1, by omega⟩
    have hm' (i) : A i ≤ E+1 := (hm _ _ (Fin.le_last i) (Nat.lt_succ_self n)).trans_eq hE
    have hα' (i) : IsUnit (α i) := hα _ i.isLt
    have H' := ih (t := s) (h := E+1) (fun i hi ↦ hα i (by omega))
      (fun i j hij hj ↦ hm i j hij (by omega)) hrn hl
      (fun i hi hj ↦ hh i hi (by omega)) H (by omega)
      (fun i hi ↦ (hm i n hi.le (by omega)).trans_eq hE)
    let c := min e (a t.val)
    have hleft (i : Fin (n+1)) (hi : i < s) : A i ≤ c :=
      le_min (he _ (lt_of_lt_of_le hi hl)) (hm _ _ hi.le (by omega))
    have hright (i : Fin (n+1)) (hi : s ≤ i) : c ≤ A i :=
      (min_le_right _ _).trans (hm _ _ hi i.isLt)
    obtain ⟨x,hx,hZ⟩ := higher_last hp ht hψ hω hz s hα' hm' hleft hright hE
      ((min_le_left _ _).trans (show e ≤ E by omega)) Z H'
    exact ⟨x, marked_raise hp ht hψ hα' hm' (hE.symm.le.trans (hb n (by omega))) hx,hZ⟩

/-- Extending the sorted prefix by strictly larger exponents does not change
the zero test at the upper degree bound. -/
theorem marked_higher {r n e : ℕ} {t : Fin (n+1)} (a : ℕ → ℕ) (u : ℕ → O)
    (hα : ∀ i < n, IsUnit (u i)) (hm : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (hr : r ≤ n) (hl : t.val ≤ r) (he : ∀ i < r, a i ≤ e)
    (hh : ∀ i, r ≤ i → i < n → e < a i)
    (Z : Prop) (H : ∃ x, Marked hψ ω (fun i : Fin r ↦ a i.val) (fun i ↦ u i.val) e
      (⟨t.val, by omega⟩ : Fin (r+1)) (top (fun i : Fin r ↦ a i.val) t.val) x ∧ (x=0 ↔ Z)) :
    ∃ x, Marked hψ ω (fun i : Fin n ↦ a i.val) (fun i ↦ u i.val)
      (e + ∑ i : Fin n, a i.val) t (top (fun i : Fin n ↦ a i.val) t.val) x ∧ (x=0 ↔ Z) := by
  refine higher_aux hp ht hψ hω hz a u hα hm hr hl he hh Z H (Nat.le_add_right _ _) ?_
  intro i hi
  exact le_add_left (single_le_sum (f := fun i : Fin n ↦ a i.val)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ ⟨i,hi⟩))

end RamifiedSiegelSeries.Local.Sharp

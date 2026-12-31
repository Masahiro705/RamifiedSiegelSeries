module

public import RamifiedSiegelSeries.TrivialExchange

/-! # Inductive proof of trivial-character degree descent -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [∀ i, Fintype (Level π i)]
    {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a b : O} {z : ℂ}


variable (H : Aux π ω z) (hψ : ConductorZero π ψ)
include H

/-- An intermediate value of e need only be within one step of the maximum.
This extra freedom allows a maximal elementary divisor to be lowered even
when its multiplicity is greater than one. -/
theorem rec_extension {σ Y : ℂ}
    (step : Rec hψ ω z A α a (e+1) σ Y)
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e+1) :
    Rec hψ ω z A α a e σ Y :=
  (rec_advance H hψ hα ha hA _ _).mp step

omit H in
private theorem cons_repr {B : Type*} (u : Fin (m+1) → B) {b : B} (h : u 0 = b) :
    u = Fin.cons b (fun i => u i.succ) := by
  funext i
  cases i using Fin.cases <;> simp [h]

set_option maxHeartbeats 900000 in
/-- Induct first on degree, then on the sum of the elementary divisors. -/
private theorem rec_bound {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a : O} (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)
    (σ Y : ℂ) (hr : Regular (seriesParams hψ ω z σ) (m+1))
    (N : ℕ) (hN : e + ∑ i, A i < N) : Rec hψ ω z A α a e σ Y := by
  cases e with
  | zero =>
    have he : A = 0 := funext fun i => Nat.eq_zero_of_le_zero (hA i)
    rw [he]
    exact rec_unit H hψ hα ha σ Y
  | succ e =>
    apply (rec_advance H hψ hα ha hA σ Y).mpr
    by_cases h : ∀ i, A i ≤ e
    · exact rec_bound hα ha h σ Y hr (N-1) (by omega)
    push Not at h
    obtain ⟨i,hi⟩ := h
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      let ρ := Equiv.swap 0 i
      let U := fun j : Fin m => A (ρ j.succ)
      let β := fun j : Fin m => α (ρ j.succ)
      let b := α i
      have hb : IsUnit b := hα i
      have hβ (j) : IsUnit (β j) := hα _
      have hU (j) : U j ≤ e+1 := hA _
      have he : A ∘ ρ = Fin.cons (e+1) U := cons_repr _ (by
        simp only [Function.comp_apply,ρ,Equiv.swap_apply_left]; have := hA i; omega)
      have hu : α ∘ ρ = Fin.cons b β := cons_repr _ (by simp [ρ,b])
      have hs : ∑ j, A j = (e+1) + ∑ j, U j := by
        rw [← Equiv.sum_comp ρ A]
        change (∑ j, (A ∘ ρ) j) = _
        rw [he,Fin.sum_univ_succ]
        simp
      rw [rec_perm H hψ A α a e ρ σ Y,he,hu]
      have ha' (s y : ℂ) (hr' : Regular (seriesParams hψ ω z s) (m+1)) :
          Rec hψ ω z U β a e s y := by
        exact rec_extension H hψ (rec_bound hβ ha hU s y hr' (N-1) (by omega)) hβ ha hU
      have hb' (s y : ℂ) (hr' : Regular (seriesParams hψ ω z s) (m+1)) :
          Rec hψ ω z U β b (e+1) s y := rec_bound hβ hb hU s y hr' (N-1) (by omega)
      have hr' : Regular (seriesParams hψ ω z (σ-1)) (m+1) := by
        rw [H.shift hψ]
        exact hr.raise
      apply rec_swap H hψ hβ ha hb hU σ Y hr (ha' _ _ hr.lower) (hb' _ _ hr.lower)
        (fun y => ha' _ y hr') (fun y => hb' _ y hr')
      exact rec_bound (cons_all ha hβ) hb
        (cons_all (P := (· ≤ e+1)) (Nat.le_succ _) hU) σ Y hr (N-1) (by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]; omega)
termination_by (m,N)
decreasing_by
  all_goals
    subst_vars
    first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem rec_all (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)
    (σ Y : ℂ) (hr : Regular (seriesParams hψ ω z σ) (m+1)) :
    Rec hψ ω z A α a e σ Y :=
  rec_bound H hψ hα ha hA σ Y hr _ (Nat.lt_succ_self _)

end RamifiedSiegelSeries.Local.Trivial

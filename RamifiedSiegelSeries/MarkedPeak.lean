module

public import RamifiedSiegelSeries.MarkedStep
public import RamifiedSiegelSeries.MarkedRun
public import RamifiedSiegelSeries.MarkedBounds
public import RamifiedSiegelSeries.LocalPeakFactor

/-!
# Top coefficient of a positive plateau, from the actual period sum

Keep the first b+d coordinates fixed and allow any number of trailing
coordinates at the lowered exponent. The two branches lower or delete
the last member of the plateau. In both cases the surviving prefix is
unchanged. In particular no order assumption on the unit signs is needed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Sharp
open Matrix Finset Insertion Polynomial
open scoped Classical

variable {m n h c D b d e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)]
    {A : Fin n → ℕ} {α : Fin n → O} {t : Fin (n+1)} {x z : ℂ}

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))

include hp ht hω hz

theorem marked_peak (a : ℕ → ℕ) (v : ℕ → ℂ)
    (ha : ∀ i < b, a i < e+1) (hd : ∀ i, b ≤ i → i < b+d → a i = e+1)
    (hα : ∀ i, IsUnit (α i)) (hn : b+d ≤ n)
    (hi : ∀ i : Fin n, i.val < b+d → A i = a i.val)
    (hu : ∀ i : Fin n, i.val < b+d → signs ω α i = v i.val)
    (hs : ∀ i : Fin n, b+d ≤ i.val → A i = e) :
    Marked hψ ω A α (e+1) t ((e+2)*(n-t.val))
      (Peak.lead (fixedParams hψ ω z 1) a v (e+1) t.val b d (n-t.val)) := by
  induction d generalizing n with
  | zero =>
    have hm (i : Fin n) : A i ≤ e := by
      rcases lt_or_ge i.val (b+0) with hl|hl
      · rw [hi i hl]
        exact Nat.le_of_lt_succ (ha _ hl)
      exact (hs i hl).le
    by_cases hk : n - t.val = 0
    · rw [hk,mul_zero,Peak.lead_zero_k]
      exact marked_empty hp ht hψ hz hα (fun i => (hm i).trans (Nat.le_succ _)) hk
    have hzero : excess e A = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hm i)
    have H := marked_zero (ω := ω) (t := t) (D := (e+2)*(n-t.val)) hp ht hψ hα
      (fun i => (hm i).trans (Nat.le_succ _)) (Nat.le_succ _) (by
        rw [hzero,add_zero,Nat.succ_mul (e+1)];omega)
    convert H using 1
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hk,Peak.lead_zero_d]
  | succ d ih =>
    have hmax (l) (hl : l < b+(d+1)) : a l ≤ e+1 := by
      rcases lt_or_ge l b with h|h
      · exact (ha l h).le
      exact (hd _ h hl).le
    have hm (i : Fin n) : A i ≤ e+1 := by
      rcases lt_or_ge i.val (b+(d+1)) with hl|hl
      · rw [hi i hl]
        exact hmax _ hl
      rw [hs i hl]
      omega
    by_cases hk : n - t.val = 0
    · rw [hk,mul_zero,Peak.lead_zero_k]
      exact marked_empty hp ht hψ hz hα hm hk
    cases n with
    | zero => omega
    | succ m =>
      let j : Fin (m+1) := ⟨b+d,by omega⟩
      have hj : A j = e+1 := (hi j (by simp [j])).trans (hd _ (by simp [j]) (by simp [j]))
      let t₀ : Fin (m+1) := ⟨t.val,by omega⟩
      have he : t = t₀.castSucc := Fin.ext rfl
      rw [he,Fin.val_castSucc]
      have hshort (l) (h : b ≤ l) (h' : l < b+d) := hd l h (by omega)
      have hl := ih (t := t₀.castSucc) (A := Function.update A j e) hshort hα (by omega)
        (fun i h => by
          rw [Function.update_of_ne (show i ≠ j by simp [j,Fin.ext_iff];omega)]
          exact hi i (by omega))
        (fun i h => hu i (by omega))
        (fun i h => by
          by_cases h' : i = j
          · simp [h']
          rw [Function.update_of_ne h']
          exact hs i (by simp [j,Fin.ext_iff] at h';omega))
      let B := A ∘ j.succAbove
      let β := α ∘ j.succAbove
      have hb (i : Fin m) (h : i.val < b+d) : B i = a i.val := by
        rw [show B i = A (j.succAbove i) from rfl,j.succAbove_of_castSucc_lt i h]
        exact hi _ (by simp;omega)
      have hw (i : Fin m) (h : i.val < b+d) : signs ω β i = v i.val := by
        change signs ω α (j.succAbove i) = _
        rw [j.succAbove_of_castSucc_lt i h]
        exact hu _ (by simp;omega)
      have hs' (i : Fin m) (h : b+d ≤ i.val) : B i = e := by
        rw [show B i = A (j.succAbove i) from rfl,j.succAbove_of_le_castSucc i h]
        exact hs _ (by simp;omega)
      have hr := ih (t := t₀) (A := B) (α := β) hshort (fun i => hα _) (by omega) hb hw hs'
      have hk' : m+1-t₀.val = (m-t₀.val)+1 := by omega
      rw [Fin.val_castSucc,hk',Nat.mul_succ] at hl
      have H := marked_step hp ht hψ hω hz hα hm hj hl hr
      let p := fixedParams hψ ω z 1
      have hz0 : p.z ≠ 0 := fun h =>
        (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by change z = 0 at h; simp [h])
      have hf := peak_factor p hz0 rfl a v (e := e+1) (show b+d ≤ m by omega)
        (fun l h => (hmax l (by omega)).trans (Nat.le_succ _))
        B (signs ω β) hb hw (fun i h => by rw [hs' i h])
      have huj : ω (algebraMap O F (-α j)) = v (b+d) := hu j (by simp [j])
      rw [huj,hf] at H
      rw [hk',Nat.mul_succ,Peak.lead_step,Nat.add_sub_of_le (show t₀.val ≤ m by omega)]
      exact H

end RamifiedSiegelSeries.Local.Sharp

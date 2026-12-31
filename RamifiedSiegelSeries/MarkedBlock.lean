module

public import RamifiedSiegelSeries.MarkedPeak
public import RamifiedSiegelSeries.MarkedUnit
import RamifiedSiegelSeries.StablePolynomial

/-! # Cancellation in the last block of equal exponents -/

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

theorem marked_block {t : Fin (b+d+1)} (a : ℕ → ℕ) (u : ℕ → O)
    (hα : ∀ i < b+d, IsUnit (u i)) (hb : b ≤ t.val) (ht' : t.val < b+d)
    (ha : ∀ i < b, a i < e) (hd : ∀ i, b ≤ i → i < b+d → a i = e) :
    ∃ x, Marked hψ ω (fun i : Fin (b+d) => a i.val) (fun i => u i.val) e t
        (top (fun i : Fin (b+d) => a i.val) t.val) x ∧
      (x = 0 ↔ Cancellation.criterion (fun l => ω (algebraMap O F (-u (b+l))))
        (Peak.count a e b) d (b+d-t.val)) := by
  let v := fun l => ω (algebraMap O F (-u l))
  have htop : top (fun i : Fin (b+d) => a i.val) t.val = (e+1)*(b+d-t.val) := by
    have H := Peak.top_const (A := fun i : Fin (b+d) => a i.val) (e := e)
      ht'.le (fun i hi => hd _ (hb.trans hi) i.isLt)
    rw [Nat.mul_comm,Nat.sub_mul]
    omega
  rw [htop]
  cases e with
  | zero =>
    have h : b = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (ha 0 (by omega))
    have he : (fun i : Fin (b+d) => a i.val) = fun _ => 0 :=
      funext fun i => hd _ (by omega) i.isLt
    rw [he,Nat.zero_add,one_mul,show Peak.count a 0 b = 0 by simp [Peak.count,h]]
    obtain ⟨x,H,hx⟩ := marked_unit hp ht hψ hω hz (t := t)
      (α := fun i => u i.val) (fun i => hα _ i.isLt) v (fun _ => rfl)
    refine ⟨x,H,hx.trans ?_⟩
    simp only [v,h,Nat.zero_add]
  | succ e =>
    let p := fixedParams hψ ω z 1
    refine ⟨_,marked_peak hp ht hψ hω hz (t := t) a v ha hd
      (fun i => hα _ i.isLt) le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => (i.isLt.not_ge hi).elim),?_⟩
    have hq : 1 < (Nat.card (Level π 1) : ℝ) := by
      exact_mod_cast residue_card_gt_one (π := π)
        (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
    have hpq : p.q = ((Nat.card (Level π 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_natCast]
      exact hz
    have hn : Peak.correction p (e+1) (b+d-t.val) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (hpq.trans_ne
        (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne')))
    rw [Peak.lead,mul_eq_zero,or_iff_right hn]
    exact Peak.factor_run_iff (a := a) (v := v) (t := t.val) (b := b) hq hpq one_ne_zero
      (fixed_four hp hψ hω hz) (fun i hi => hω.2.2.1 _ (hα i hi).neg)
      (fun i hi => hd _ (by omega) (by omega)) (by omega) (by omega)

end RamifiedSiegelSeries.Local.Sharp

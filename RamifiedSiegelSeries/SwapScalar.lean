module

public import RamifiedSiegelSeries.SwapBulk
public import RamifiedSiegelSeries.SwapIdentity

/-!
# Which adjacent classes require a two-term comparison?

In the indicated orientation conjugation multiplies the bulk by q. On
the remaining classes the local scalar already agrees, except when both
positions are fixed at the critical depth.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Kind

variable {n : ℕ} (w : Window n) (p : Params)

def Ahead (x y : Kind) : Prop :=
  (x = stay ∨ x = go) ∧ (y = cold ∨ y = back) ∨
  x = peak ∧ y ≠ peak ∨ x = go ∧ y = stay

theorem scalar_order (hz : p.z ≠ 0) {x y : Kind} (h : Ahead x y) :
    w.scalar p false x y + p.q * w.scalar p false y x =
    w.scalar p true x y + p.q * w.scalar p true y x := by
  cases x <;> cases y <;> simp [Ahead] at h <;> simp [scalar,legal,R,S]
  all_goals first | exact w.top_step p hz | unfold Params.q; field_simp
  all_goals simp [top,w.ne.symm]

theorem scalar_neutral {x y : Kind} (h : ¬ Ahead x y) (h' : ¬ Ahead y x)
    (hs : ¬ (x = stay ∧ y = stay)) :
    w.scalar p false x y = w.scalar p true x y := by
  cases x <;> cases y <;> simp [Ahead] at h h' hs <;> simp [scalar,legal,R,S]

end RamifiedSiegelSeries.Insertion.Swap.Window

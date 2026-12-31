module

public import RamifiedSiegelSeries.GlobalFlagPrime
public import RamifiedSiegelSeries.GlobalPrimitiveFE
public import RamifiedSiegelSeries.HassePadic

/-! # The fixed isotropic plane at level p and its incidences -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag

def vertical (p : ℕ) (l : Line) : Prop := ∀ j : Fin 2, (l.val (.inl j) : ZMod p) = 0

instance (p : ℕ) (l : Line) : Decidable (vertical p l) := by
  classical exact inferInstanceAs (Decidable (∀ j : Fin 2, (l.val (.inl j) : ZMod p) = 0))

open Matrix
open scoped MatrixGroups

variable (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ)

def SideSplit (l : Line) : Prop :=
  ∃ (γ : SL(2,ℤ)) (w : ℂ), ‖w‖ ≤ 1 ∧ ∀ t : Prim,
    let P := (exchange.symm (l,t)).1
    let u : Elliptic.Coord := t.val ᵥ* γ
    let A := w * Elliptic.legendre p (u 0)
    let B := if (u 0 : ZMod p) = 0 then w * Elliptic.legendre p (u 1) else 0
    planeWeight p ω 2 P = (if vertical p l then 0 else A) ∧
    planeWeight p ω 1 P = (if vertical p l then A else B) ∧
    planeWeight p ω 0 P = (if vertical p l then B else 0)

def PlaneSplit (P : Plane) : Prop :=
  ∃ γ : SL(2,ℤ), ∀ u : Prim,
    let l := (exchange (P,u)).1
    (planeWeight p ω 2 P ≠ 0 → ¬ vertical p l) ∧
    (planeWeight p ω 1 P ≠ 0 → (vertical p l ↔ ((u.val ᵥ* γ) (0 : Fin 2) : ZMod p) = 0)) ∧
    (planeWeight p ω 0 P ≠ 0 → vertical p l)

end RamifiedSiegelSeries.Spherical.Flag

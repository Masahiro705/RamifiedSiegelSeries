module

public import RamifiedSiegelSeries.FlagArithmeticLinear

/-! # The line parabolic inside each integral plane -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix Local Local.PadicModel Elliptic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

open Arithmetic

variable {P : Plane} {j : Fin (2+1)}

theorem vertical_plane (p : ℕ) [Fact p.Prime] (P : Plane) (u : Prim) :
    vertical p (exchange (P,u)).1 ↔ ∀ i, lin (C p P 0 i) (C p P 1 i) u = 0 := by
  rw [vertical,exchange_line]
  simp [lin,embed,C,vecMul,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.toBlocks₂₁]

theorem Cell_upper (c : Cell p ω P 2) (u : Prim) : ¬ vertical p (exchange (P,u)).1 := by
  rw [vertical_plane]
  intro h
  have hd := c.two_det
  rw [det_fin_two,mul_comm (C p P 0 1)] at hd
  exact lin_ne _ _ _ _ hd u (h 0) (h 1)

theorem Cell_lower (c : Cell p ω P 0) (u : Prim) : vertical p (exchange (P,u)).1 := by
  simp [vertical_plane,c.zero_C,lin]

theorem Cell_middle (c : Cell p ω P 1) :
    ∃ γ : SL(2,ℤ), ∀ u : Prim, vertical p (exchange (P,u)).1 ↔ rot p γ u 0 = 0 := by
  have h : c.E 0 1 ≠ 0 ∨ c.E 1 1 ≠ 0 := by
    by_contra! h
    exact c.unitE (by simp [det_fin_two,h.1,h.2])
  obtain ⟨γ,k,hk,hγ⟩ := triangular _ _ 0 0 h
  refine ⟨γ,fun u => ?_⟩
  have hu : lin (c.E 0 1) (c.E 1 1) u = 0 ↔ rot p γ u 0 = 0 := by
    rw [(hγ u).1,mul_eq_zero,or_iff_right hk]
  rw [vertical_plane,← hu]
  have e (i : Fin 2) : lin (C p P 0 i) (C p P 1 i) u =
      lin (c.E 0 1) (c.E 1 1) u * c.a 1 i := by
    simp only [lin,c.one_C]
    ring
  simp only [e]
  constructor
  · intro h'
    by_contra hn
    have hz (i) := (mul_eq_zero.mp (h' i)).resolve_left hn
    have had := c.det_ad
    simp [det_fin_two,hz] at had
  · exact fun h' i => by rw [h',zero_mul]

theorem plane_split (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω) (P : Plane) :
    PlaneSplit p ω P := by
  obtain ⟨j,⟨c⟩⟩ := cell_exists h2 hω P
  fin_cases j
  · refine ⟨1,fun u => ?_⟩
    change Cell p ω P 0 at c
    simp [c.val,Cell_lower c u]
  · change Cell p ω P 1 at c
    obtain ⟨γ,hγ⟩ := Cell_middle c
    refine ⟨γ,fun u => ?_⟩
    simp [c.val,hγ,rot]
  · refine ⟨1,fun u => ?_⟩
    change Cell p ω P 2 at c
    simp [c.val,Cell_upper c u]

end RamifiedSiegelSeries.Spherical.Flag

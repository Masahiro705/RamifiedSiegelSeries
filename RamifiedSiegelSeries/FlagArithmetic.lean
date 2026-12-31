module

public import RamifiedSiegelSeries.FlagArithmeticIncidence

/-! # The three degree-two ramified cusp weights on every integral flag -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix Local Local.PadicModel Elliptic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

namespace Arithmetic

variable {P : Plane} (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω)
include h2 hω

lemma top_weight (h : (C p P).det ≠ 0) :
    planeWeight p ω 2 P = legendre p (C p P).det ∧
    planeWeight p ω 1 P = 0 ∧ planeWeight p ω 0 P = 0 := by
  obtain ⟨j,⟨c⟩⟩ := cell_exists h2 hω P
  fin_cases j
  · change Cell p ω P 0 at c
    simp [c.zero_C] at h
  · exact (h c.one_det).elim
  · change Cell p ω P 2 at c
    exact ⟨c.two_val,by simp [c.val],by simp [c.val]⟩

lemma mid_weight (he : legendre p (-1) = 1) (i : Fin 2)
    (hd : (C p P).det = 0) (hm : mixed p P i ≠ 0) :
    planeWeight p ω 2 P = 0 ∧ planeWeight p ω 1 P = legendre p (mixed p P i) ∧
    planeWeight p ω 0 P = 0 := by
  obtain ⟨j,⟨c⟩⟩ := cell_exists h2 hω P
  fin_cases j
  · change Cell p ω P 0 at c
    simp [mixed_formula,c.zero_C] at hm
  · change Cell p ω P 1 at c
    exact ⟨by simp [c.val],c.one_val he i hm,by simp [c.val]⟩
  · exact (c.two_det hd).elim

lemma low_weight (h : C p P = 0) :
    planeWeight p ω 2 P = 0 ∧ planeWeight p ω 1 P = 0 ∧
    planeWeight p ω 0 P = legendre p (D p P).det := by
  obtain ⟨j,⟨c⟩⟩ := cell_exists h2 hω P
  fin_cases j
  · change Cell p ω P 0 at c
    exact ⟨by simp [c.val],by simp [c.val],c.zero_D⟩
  · exact (c.one_ne h).elim
  · exact (c.two_det (by rw [h,det_zero])).elim

lemma side_horizontal (he : legendre p (-1) = 1) (l : Line) (hv : ¬ vertical p l) :
    SideSplit p ω l := by
  have h : ∃ i : Fin 2, L p l (.inl i) ≠ 0 := by
    unfold vertical at hv
    push Not at hv
    simpa only [L_eq] using hv
  obtain ⟨i,hi⟩ := h
  have hd := det_upper (alt_xy p l) (alt_xl p l) (alt_yl p l) he i hi
  obtain ⟨γ,w,hw,hγ⟩ := triangular_character _ _ _ _ hd
  refine ⟨γ,w,hw,fun t => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := hγ t
  rw [← side_up] at h₀ h₁
  rw [← side_up,← side_mid] at h₂
  simp only [hv,ite_false]
  change planeWeight p ω 2 (point l t) = w * legendre p (rot p γ t 0) ∧
    planeWeight p ω 1 (point l t) =
      (if rot p γ t 0 = 0 then w * legendre p (rot p γ t 1) else 0) ∧
    planeWeight p ω 0 (point l t) = 0
  simp only [← h₁,← h₀]
  split
  · rename_i hC
    rw [hC,legendre_zero,← (h₂ hC).2]
    exact mid_weight h2 hω he i hC (h₂ hC).1
  · exact top_weight h2 hω ‹_›

lemma side_vertical (he : legendre p (-1) = 1) (l : Line) (hv : vertical p l) :
    SideSplit p ω l := by
  obtain ⟨i,hi⟩ := alt_nonzero p l hv
  have hd := det_lower (alt_xy p l) (alt_xl p l) (alt_yl p l) he i hi
  obtain ⟨γ,w,hw,hγ⟩ := triangular_character _ _ _ _ hd
  refine ⟨γ,w,hw,fun t => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := hγ t
  rw [← side_mid] at h₀ h₁
  rw [← side_mid,← side_low] at h₂
  simp only [hv,ite_true]
  change planeWeight p ω 2 (point l t) = 0 ∧
    planeWeight p ω 1 (point l t) = w * legendre p (rot p γ t 0) ∧
    planeWeight p ω 0 (point l t) =
      (if rot p γ t 0 = 0 then w * legendre p (rot p γ t 1) else 0)
  simp only [← h₁,← h₀]
  split
  · rename_i hm
    rw [hm,legendre_zero,← (h₂ hm).2]
    exact low_weight h2 hω (vertical_zero hv i hi t hm)
  · exact mid_weight h2 hω he i (vertical_det hv t) ‹_›

end Arithmetic

/-- The two nonzero possibilities in each line fibre share the same unit phase.
The first coordinate cuts out the exceptional residue class for the second cusp. -/
theorem side_split (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω) (he : ω (-1) = 1)
    (l : Line) : SideSplit p ω l := by
  by_cases hv : vertical p l
  · exact Arithmetic.side_vertical h2 hω (Arithmetic.sym_even hω he) l hv
  · exact Arithmetic.side_horizontal h2 hω (Arithmetic.sym_even hω he) l hv

end RamifiedSiegelSeries.Spherical.Flag

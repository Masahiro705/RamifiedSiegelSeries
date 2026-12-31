module

public import RamifiedSiegelSeries.GlobalFlagsExchangeDefs
public import RamifiedSiegelSeries.GlobalFlagShape

/-! # The symplectic quotient by a primitive line has unimodular metric -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix
open scoped UpperHalfPlane

variable (g : Sp 2 ℝ) (δ : Sp 2 ℤ)
local notation "i₀" => (Sum.inl (0 : Fin 2) : Ix 2)
local notation "j₀" => (Sum.inr (0 : Fin 2) : Ix 2)
local notation "k₀" => (Sum.inr (1 : Fin 2) : Ix 2)
local notation "l₀" => (Sum.inl (1 : Fin 2) : Ix 2)

def innerFrame : Mat 2 ℝ :=
  let h := realSp δ * g
  h.val * h.valᵀ

theorem frame_pair (i j : Ix 2) :
    innerFrame g δ i j = translated g (δ.val i) ⬝ᵥ translated g (δ.val j) := by
  simp [innerFrame,translated,dotProduct,vecMul,Matrix.mul_apply,realSp,mul_comm]

theorem frame_symm (i j : Ix 2) : innerFrame g δ i j = innerFrame g δ j i := by
  rw [frame_pair,frame_pair,dotProduct_comm]

theorem frame_relation (i j : Ix 2) :
    innerFrame g δ i i₀ * innerFrame g δ j j₀ - innerFrame g δ i j₀ * innerFrame g δ j i₀ +
    innerFrame g δ i l₀ * innerFrame g δ j k₀ - innerFrame g δ i k₀ * innerFrame g δ j l₀ =
      -J (Fin 2) ℝ i j := by
  have h := (realSp δ * g).property
  have hh : innerFrame g δ ∈ Sp 2 ℝ := mul_mem h (SymplecticGroup.transpose_mem h)
  have e := congrArg (fun M => M i j) (SymplecticGroup.mem_iff.mp hh)
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,J,Matrix.one_apply] at e
  rw [J,← e]
  ring

def minorMetric (i j : Ix 2) :=
  innerFrame g δ i j * innerFrame g δ k₀ k₀ - innerFrame g δ i k₀ * innerFrame g δ j k₀

theorem quotient_det :
    minorMetric g δ i₀ i₀ * minorMetric g δ j₀ j₀ - minorMetric g δ i₀ j₀ ^ 2 =
      innerFrame g δ k₀ k₀ ^ 2 := by
  have h₁ := frame_relation g δ i₀ j₀
  have h₂ := frame_relation g δ i₀ k₀
  have h₃ := frame_relation g δ j₀ k₀
  simp only [frame_symm g δ j₀ i₀,frame_symm g δ k₀ i₀,frame_symm g δ k₀ j₀,
    J,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.neg_apply,neg_neg,neg_zero,one_apply_eq,one_apply_ne (show (0:Fin 2) ≠ 1 by decide),
    Matrix.zero_apply] at h₁ h₂ h₃
  unfold minorMetric
  linear_combination (innerFrame g δ k₀ k₀)^2 * h₁ -
    innerFrame g δ k₀ k₀ * innerFrame g δ j₀ k₀ * h₂ +
    innerFrame g δ k₀ k₀ * innerFrame g δ i₀ k₀ * h₃

theorem bottom (i j : Fin 2) :
    innerFrame g δ (.inr i) (.inr j) = gram g δ i j := by
  simp [gram,lower,innerFrame,Matrix.mul_apply]

theorem line_length : lengthSq g (lastRow δ) = innerFrame g δ k₀ k₀ :=
  (frame_pair g δ _ _).symm

theorem line_pos : 0 < innerFrame g δ k₀ k₀ := by
  rw [bottom]
  exact last_pos g δ

theorem minor_pos : 0 < minorMetric g δ j₀ j₀ := by
  have he : minorMetric g δ j₀ j₀ = volSq δ g := by
    simp only [discriminant,minorMetric,bottom,sq]
  rw [he]
  exact volSq_pos g δ

def lineShape : ℍ :=
  ⟨⟨minorMetric g δ i₀ j₀ / minorMetric g δ j₀ j₀,
    innerFrame g δ k₀ k₀ / minorMetric g δ j₀ j₀⟩,div_pos (line_pos g δ) (minor_pos g δ)⟩

theorem lineShape_eval (v : Elliptic.Coord) :
    Elliptic.height (lineShape g δ) v =
      ((v 0:ℝ)^2 * minorMetric g δ i₀ i₀ + 2*v 0*v 1 * minorMetric g δ i₀ j₀ +
        (v 1:ℝ)^2 * minorMetric g δ j₀ j₀) / innerFrame g δ k₀ k₀ := by
  have hv : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
  have h := Elliptic.height_row (lineShape g δ) (v 0) (v 1)
  rw [hv] at h
  rw [h]
  change ((v 1:ℝ) + (v 0:ℝ)*(minorMetric g δ i₀ j₀ / minorMetric g δ j₀ j₀))^2 /
    (innerFrame g δ k₀ k₀ / minorMetric g δ j₀ j₀) + (v 0:ℝ)^2 *
     (innerFrame g δ k₀ k₀ / minorMetric g δ j₀ j₀) = _
  have hd := minor_pos g δ
  have hr := line_pos g δ
  field_simp
  rw [← quotient_det g δ]
  ring

end RamifiedSiegelSeries.Spherical.Flag

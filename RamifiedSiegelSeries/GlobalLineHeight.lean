module

public import RamifiedSiegelSeries.GlobalLineMetric

/-! # The two flag heights in the line-first coordinates -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix
variable (g : Sp 2 ℝ)

theorem wedge_height (x y : Ix 2 → ℤ) :
    height (metric g) (wedge x y) = (Nat.factorial 2:ℝ) *
      (lengthSq g x * lengthSq g y - (translated g x ⬝ᵥ translated g y)^2) := by
  let A : Matrix (Fin 2) (Ix 2) ℝ := Matrix.of ![fun i => (x i:ℝ),fun i => (y i:ℝ)]
  have he (j : Choice 2) : ((A*g.val).submatrix id j).det =
      ((fun i => (wedge x y i:ℝ)) ᵥ* tensor g.val) j := by
    rw [det_minor_mul,vecMul,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.det_fin_two,A,wedge,tensor]
  have hr : A*g.val = Matrix.of ![translated g x,translated g y] := by
    ext i j
    fin_cases i <;> rfl
  have hd : ((A*g.val) * (A*g.val)ᵀ).det =
      lengthSq g x * lengthSq g y - (translated g x ⬝ᵥ translated g y)^2 := by
    rw [hr,Matrix.det_fin_two]
    change lengthSq g x * lengthSq g y -
      (translated g x ⬝ᵥ translated g y)*(translated g y ⬝ᵥ translated g x) = _
    rw [dotProduct_comm (translated g y),sq]
  rw [← hd,← binet,height,metric,← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose]
  simp only [dotProduct,he,sq]

variable (δ : Sp 2 ℤ)
local notation "i₀" => (Sum.inl (0 : Fin 2) : Ix 2)
local notation "j₀" => (Sum.inr (0 : Fin 2) : Ix 2)
local notation "k₀" => (Sum.inr (1 : Fin 2) : Ix 2)

theorem translated_side (v : Elliptic.Coord) :
    translated g (sideRow δ v) = (v 0:ℝ) • translated g (δ.val i₀) +
      (v 1:ℝ) • translated g (δ.val j₀) := by
  have h : (fun i => (sideRow δ v i:ℝ)) =
      (v 0:ℝ) • (fun i => (δ.val i₀ i:ℝ)) + (v 1:ℝ) • (fun i => (δ.val j₀ i:ℝ)) := by
    ext i
    simp [sideRow]
  rw [translated,h,add_vecMul,smul_vecMul,smul_vecMul]
  rfl

theorem side_height (t : Elliptic.Coord) :
    height (metric g) (side δ t) = (Nat.factorial 2:ℝ) *
      (lengthSq g (lastRow δ) * Elliptic.height (lineShape g δ) t) := by
  rw [side,wedge_height,lineShape_eval,line_length,mul_div_cancel₀ _
    (line_pos g δ).ne',lengthSq,translated_side,lastRow]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    ← frame_pair,frame_symm g δ j₀ i₀,minorMetric]
  ring

theorem plane_line {v : ↥(oriented 2)} {l : Line} {t : Elliptic.Coord}
    (h : v.val = side (frame l) t) :
    volSq (liftFrame v) g = lengthSq g l.val * Elliptic.height (lineShape g (frame l)) t := by
  have he := metric_height (liftFrame v) g
  rw [liftFrame_spec,h,side_height,frame_spec] at he
  exact (mul_left_cancel₀ (by positivity : (Nat.factorial 2:ℝ) ≠ 0) he).symm

theorem length_pos (l : Line) : 0 < lengthSq g l.val := by
  rw [← frame_spec l,line_length]
  exact line_pos g (frame l)

end RamifiedSiegelSeries.Spherical.Flag

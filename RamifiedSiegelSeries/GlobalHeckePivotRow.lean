module

public import RamifiedSiegelSeries.Border
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Elimination in the singular first-pivot stratum

For a symmetric matrix with upper-left entry zero and nonzero border,
move the border onto its first coordinate. A shear normalizes the
partner's diagonal to one and clears its other entries. A second shear
splits off the diagonal pair (−t²,1).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n : ℕ} {K : Type*} [Field K]

theorem corner_congruence (g : Matrix (Fin n) (Fin n) K)
    (x : K) (y : Fin n → K) (S : Sym n K) :
    congruence (Local.corner 1 g) (border x y S) =
      border x (g *ᵥ y) (congruence g S) := by
  apply Subtype.ext
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [congruence,Local.corner,Matrix.mul_apply,Fin.sum_univ_succ,mulVec,dotProduct,mul_comm,Function.swap]

theorem move_border {y : Fin (n+1) → K} (hy : y ≠ 0) :
    ∃ (g : Matrix (Fin (n+1)) (Fin (n+1)) K) (t : K),
      IsUnit g ∧ t ≠ 0 ∧ g *ᵥ y = Fin.cons t 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  let e := Equiv.swap 0 i
  let z := y ∘ e
  have hz : z 0 ≠ 0 := by simpa [z,e] using hi
  let v : Fin (n+1) → K := Fin.cons (0:K) (fun j : Fin n => -z j.succ / z 0)
  have hunit : IsUnit (e.permMatrix K) := by
    exact ⟨⟨e.permMatrix K,(e⁻¹).permMatrix K,by rw [← permMatrix_mul,inv_mul_cancel,permMatrix_one],
      by rw [← permMatrix_mul,mul_inv_cancel,permMatrix_one]⟩,rfl⟩
  refine ⟨_,z 0,(Elim.shear_unit (show v 0 = 0 from rfl)).mul hunit,hz,?_⟩
  rw [← mulVec_mulVec,permMatrix_mulVec]
  change Elim.shear v 0 *ᵥ z = _
  rw [Elim.shear,add_mulVec,one_mulVec,vecMulVec_mulVec,single_dotProduct,one_mul]
  funext k
  cases k using Fin.cases with
  | zero => simp [v]
  | succ k => simp [v,mul_div_cancel₀ _ hz]

/-- Kill the remaining row in the tail without changing the hyperbolic border. -/
theorem split_partner (h2 : (2:K) ≠ 0) {t : K} (ht : t ≠ 0)
    (d : K) (z : Fin n → K) (S : Sym n K) :
    ∃ g : Matrix (Fin (n+2)) (Fin (n+2)) K, IsUnit g ∧
      congruence g (border 0 (Fin.cons t 0) (border d z S)) =
        border 0 (Fin.cons t 0) (border 1 0 S) := by
  let v : Fin (n+1) → K := Fin.cons ((1-d)/(2*t)) (fun i => -z i/t)
  refine ⟨_,Elim.shear_unit (show (Fin.cons (0:K) v : Fin (n+2) → K) 0 = 0 from rfl),?_⟩
  rw [border_shear]
  have he : shearTail 0 (Fin.cons t 0) v (border d z S) = border 1 0 S := by
    apply Subtype.ext
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [shearTail,v] <;> field_simp <;> ring
  rw [he]
  simp

theorem split_hyperbolic (t : K) (S : Sym n K) :
    ∃ g : Matrix (Fin (n+2)) (Fin (n+2)) K, IsUnit g ∧
      congruence g (border 0 (Fin.cons t 0) (border 1 0 S)) =
        border (-(t^2)) 0 (border 1 0 S) := by
  let u : Fin (n+2) → K := Fin.cons (-t) 0
  let j := Fin.succ (0 : Fin (n+1))
  refine ⟨_,Elim.shear_unit (show u j = 0 by simp [u,j]),?_⟩
  apply Subtype.ext
  dsimp only [congruence, Elim.shear]
  rw [transpose_add, transpose_one, transpose_vecMulVec, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_vecMulVec, mulVec_single_one, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul,
    single_one_vecMul]
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp only [Matrix.add_apply,Matrix.row_apply,Matrix.col_apply,vecMulVec_apply,u,j,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,border_zero,
      border_row,border_col,border_tail,zero_mul,mul_zero,add_zero,zero_add]
  · ring
  all_goals
    rename_i i
    cases i using Fin.cases <;> simp

end RamifiedSiegelSeries.GlobalHecke

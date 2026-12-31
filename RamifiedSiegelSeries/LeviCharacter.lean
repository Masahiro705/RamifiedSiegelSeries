module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Characters of the Levi subgroup

Scaling row i by 2 conjugates each transvection in position (i,j)
to its square. This kills every transvection under a scalar character.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem levi_character_transvection (h2 : (2:K) ≠ 0)
    (c : GeneralLinearGroup (Fin n) K →* ℂ) (a : GeneralLinearGroup (Fin n) K)
    (t : TransvectionStruct (Fin n) K) (ha : a.val = t.toMatrix) : c a = 1 := by
  let D : GeneralLinearGroup (Fin n) K :=
    GeneralLinearGroup.diagonal fun i => if i = t.i then Units.mk0 2 h2 else 1
  have he : D * a = (a * a) * D := by
    apply Units.ext
    simp only [Units.val_mul, ha, TransvectionStruct.toMatrix,
      transvection_mul_transvection_same _ _ t.hij, D, GeneralLinearGroup.coe_diagonal_apply]
    rw [transvection, transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hi : t.i = i
    · subst i
      by_cases hj : t.j = j
      · subst j
        simp [t.hij.symm, two_mul]
      simp [hj]
    simp [hi]
  have eq := congrArg c he
  simp only [map_mul] at eq
  have hn : c (D * a) ≠ 0 := ((Group.isUnit (D * a)).map c).ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_one, map_mul]
  rw [mul_assoc, mul_comm (c D)]
  exact eq.symm

/-- A scalar character agreeing with a determinant character on all diagonal
matrices agrees everywhere. This includes the trivial Levi group in rank zero. -/
theorem levi_character (h2 : (2:K) ≠ 0) (c : GeneralLinearGroup (Fin n) K →* ℂ)
    (d : K →* ℂ) (hd : ∀ a : GeneralLinearGroup (Fin n) K,
      (∃ t, a.val = Matrix.diagonal t) → c a = d a.val.det)
    (a : GeneralLinearGroup (Fin n) K) : c a = d a.val.det := by
  let P (M : Matrix (Fin n) (Fin n) K) :=
    ∀ b : GeneralLinearGroup (Fin n) K, b.val = M → c b = d b.val.det
  suffices P a.val from this a rfl
  refine diagonal_transvection_induction_of_det_ne_zero P a.val a.det_ne_zero ?_ ?_ ?_
  · exact fun t _ b h => hd b ⟨t,h⟩
  · intro t b h
    rw [levi_character_transvection h2 c b t h, h]
    simp
  · intro A B hA hB pA pB b h
    let X := GeneralLinearGroup.mkOfDetNeZero A hA
    let Y := GeneralLinearGroup.mkOfDetNeZero B hB
    rw [show b = X*Y from Units.ext h, map_mul, pA X rfl, pB Y rfl, Units.val_mul,
      det_mul, map_mul]

end RamifiedSiegelSeries.FiniteFourier

module

public import RamifiedSiegelSeries.WeylSimilitude
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Passing an upper digit through a partial Weyl representative

For P the projection onto the last j coordinates, put Q = 1−P. The
pieces QSQ and PSQ of the digit are absorbed by a Siegel parabolic
whose lower determinant is one. The similitude gives a second parabolic
whose lower determinant is the j-th power of the uniformizer.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n : ℕ} {F : Type*} [Field F]

def proj (F : Type*) [Field F] (t : Fin (n+1)) : Matrix (Fin n) (Fin n) F :=
  diagonal (fun i : Fin n => if i.val + t.val < n then (0:F) else 1)

theorem proj_idem (F : Type*) [Field F] (t : Fin (n+1)) :
    proj F t * proj F t = proj F t := by
  unfold proj
  rw [diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun i => ?_)
  split <;> simp

def chart (t : Fin (n+1)) (S : Sym n F) : Block n F :=
  let P := proj F t
  fromBlocks (1-P) (-P) P (P*S.val*P+(1-P))

theorem chart_mem (t : Fin (n+1)) (S : Sym n F) :
    chart t S ∈ symplecticGroup (Fin n) F := by
  let P := proj F t
  have e : P * P = P := proj_idem _ _
  have et : Pᵀ = P := diagonal_transpose _
  have hP : P * (1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,e,sub_self]
  have hQ : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,e,sub_self]
  change fromBlocks (1-P) (-P) P (P*S.val*P+(1-P)) ∈ _
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub,transpose_one,transpose_neg,transpose_add,transpose_mul,et,S.property.eq,
    Matrix.mul_add,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_neg,hP,hQ,e,Matrix.mul_assoc]
  simp [← Matrix.mul_assoc,e,hQ]
  rw [Matrix.mul_sub,Matrix.mul_one,hQ,sub_zero,sub_add_cancel]

theorem cross_factor (t : Fin (n+1)) (S : Sym n F) :
    ∃ A B D : Matrix (Fin n) (Fin n) F, fromBlocks A B 0 D ∈ symplecticGroup (Fin n) F ∧
      D.det = 1 ∧ weyl F t * unipotent S = fromBlocks A B 0 D * chart t S := by
  let P := proj F t
  let Q := 1-P
  let T := S.val
  have e : P * P = P := proj_idem _ _
  have ep : Q * P = 0 := by rw [show Q = 1-P from rfl,Matrix.sub_mul,Matrix.one_mul,e,sub_self]
  have eq : P * Q = 0 := by rw [show Q = 1-P from rfl,Matrix.mul_sub,Matrix.mul_one,e,sub_self]
  have ee : Q * Q = Q := by
    conv_lhs => rhs; change 1-P
    rw [Matrix.mul_sub,Matrix.mul_one,ep,sub_zero]
  have et : Pᵀ = P := diagonal_transpose _
  have eqt : Qᵀ = Q := by rw [show Q = 1-P from rfl,transpose_sub,transpose_one,et]
  have ett : Tᵀ = T := S.property.eq
  have splitQ (X : Matrix (Fin n) (Fin n) F) : X * P + X * Q = X := by
    rw [← Matrix.mul_add,show P+Q = 1 by unfold Q; abel,Matrix.mul_one]
  have xpq (X : Matrix (Fin n) (Fin n) F) : X * P * Q = 0 := by
    rw [Matrix.mul_assoc,eq,Matrix.mul_zero]
  have xqp (X : Matrix (Fin n) (Fin n) F) : X * Q * P = 0 := by
    rw [Matrix.mul_assoc,ep,Matrix.mul_zero]
  have xpp (X : Matrix (Fin n) (Fin n) F) : X * P * P = X * P := by
    rw [Matrix.mul_assoc,e]
  have xqq (X : Matrix (Fin n) (Fin n) F) : X * Q * Q = X * Q := by
    rw [Matrix.mul_assoc,ee]
  refine ⟨1-Q*T*P,Q*T*Q,1+P*T*Q,?_,?_,?_⟩
  · rw [SymplecticGroup.fromBlocks_mem_iff]
    simp only [transpose_add,transpose_sub,transpose_mul,transpose_one,transpose_zero,
      Matrix.zero_mul,Matrix.mul_zero,et,eqt,ett,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc,xpq,xqp,add_zero,sub_zero,sub_add_cancel,and_self]
  · rw [det_one_add_mul_comm,← Matrix.mul_assoc,ep,Matrix.zero_mul,add_zero,det_one]
  · change fromBlocks Q (-P) P Q * fromBlocks 1 T 0 1 =
      _ * fromBlocks Q (-P) P (P*T*P+Q)
    simp only [fromBlocks_multiply,fromBlocks_inj,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
      Matrix.zero_mul,Matrix.mul_neg,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      ← Matrix.mul_assoc,xpq,xqp,xpp,xqq,neg_zero,sub_zero,add_zero,zero_add,true_and]
    constructor
    · conv_lhs => lhs; rw [← splitQ (Q*T)]
      abel
    · conv_lhs => lhs; rw [← splitQ (P*T)]
      abel

theorem scale_weyl (u : Fˣ) (t : Fin (n+1)) :
    similitude u⁻¹ (weyl F t) =
      fromBlocks (partialUnit u⁻¹ t) 0 0 (partialUnit u t) * weyl F t := by
  let P := proj F t
  have h (v : Fˣ) : partialUnit v t * P = (v:F) • P := by
    unfold P proj partialUnit
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply]
    split_ifs <;> simp
  have e (v : Fˣ) : partialUnit v t * (1-P) = 1-P := by
    rw [Matrix.mul_sub,Matrix.mul_one,h]
    ext i j
    simp [P,proj,partialUnit,diagonal_apply,Matrix.one_apply]
    split_ifs <;> simp
  change similitude u⁻¹ (fromBlocks (1-P) (-P) P (1-P)) =
    _ * fromBlocks (1-P) (-P) P (1-P)
  simp [similitude_blocks,fromBlocks_multiply,e,h]

end RamifiedSiegelSeries.GlobalHecke

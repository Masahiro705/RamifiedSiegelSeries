module

public import RamifiedSiegelSeries.GlobalBinet
public import Mathlib.Algebra.Order.Star.Real

/-! # The real symplectic metric on integral Plücker coordinates -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Finset

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R
abbrev Sp (n : ℕ) (R : Type*) [CommRing R] := symplecticGroup (Fin n) R

variable {n : ℕ} {R : Type*} [CommRing R]

def tensor (g : Mat n R) : Matrix (Choice n) (Choice n) R :=
  Matrix.of fun i j => ∏ k, g (i k) (j k)

theorem tensor_mul (g h : Mat n R) : tensor (g*h) = tensor g * tensor h := by
  ext i j
  simp only [tensor,of_apply,Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]

theorem tensor_one : tensor (1 : Mat n R) = 1 := by
  ext i j
  rw [tensor,of_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [ite_true,Matrix.one_apply_eq,prod_const_one]
  rw [ite_eq_right h]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ k) (Matrix.one_apply_ne hk)

theorem tensor_unit (g : Sp n R) : IsUnit (tensor g.val) := by
  have h (a : Sp n R) : tensor a.val * tensor (a⁻¹).val = 1 := by
    rw [← tensor_mul]
    change tensor (a*a⁻¹).val = _
    rw [mul_inv_cancel]
    exact tensor_one
  exact ⟨⟨_,_,h g,by simpa using h g⁻¹⟩,rfl⟩

def metric (g : Sp n ℝ) := tensor g.val * (tensor g.val)ᵀ

theorem metric_pos (g : Sp n ℝ) : (metric g).PosDef := by
  simpa [metric,star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (tensor_unit g)).mpr
      (Matrix.PosDef.one (R := ℝ))

def realSp (γ : Sp n ℤ) : Sp n ℝ :=
  ⟨(Int.castRingHom ℝ).mapMatrix γ.val,SymplecticGroup.map_mem γ.property (Int.castRingHom ℝ)⟩

def lower (γ : Sp n ℤ) (g : Sp n ℝ) :=
  ((realSp γ).val * g.val).submatrix Sum.inr id

theorem metric_height (γ : Sp n ℤ) (g : Sp n ℝ) :
    height (metric g) (plucker γ) = (Nat.factorial n:ℝ) *
      (lower γ g * (lower γ g)ᵀ).det := by
  have he (j : Choice n) : (lower γ g |>.submatrix id j).det =
      ((fun i => (plucker γ i:ℝ)) ᵥ* tensor g.val) j := by
    rw [show (lower γ g |>.submatrix id j) =
      ((realSp γ).val * g.val).submatrix Sum.inr j from rfl,det_submatrix_mul]
    refine sum_congr rfl fun i _ => ?_
    change ((realSp γ).val.submatrix Sum.inr i).det * _ = (plucker γ i : ℝ) * _
    congr 1
    exact ((Int.castRingHom ℝ).map_det (γ.val.submatrix Sum.inr i)).symm
  rw [← binet,height,metric,← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose]
  simp only [dotProduct,he,sq]

def move (γ : Sp n ℤ) (v : oriented n) : oriented n :=
  ⟨v.val ᵥ* tensor γ.val, by
    obtain ⟨δ,hδ⟩ := v.property
    rw [← hδ]
    exact ⟨δ * γ,funext (plucker_mul δ γ)⟩⟩

theorem move_plucker (δ γ : Sp n ℤ) :
    move γ ⟨plucker δ,δ,rfl⟩ = ⟨plucker (δ*γ),δ*γ,rfl⟩ :=
  Subtype.ext (funext (plucker_mul δ γ)).symm

def moveEquiv (γ : Sp n ℤ) : Equiv.Perm (oriented n) where
  toFun := move γ
  invFun := move γ⁻¹
  left_inv := by
    rintro ⟨_,δ,rfl⟩
    rw [move_plucker,move_plucker,mul_inv_cancel_right]
  right_inv := by
    rintro ⟨_,δ,rfl⟩
    rw [move_plucker,move_plucker,inv_mul_cancel_right]

theorem metric_translate (γ : Sp n ℤ) (g : Sp n ℝ) (v : oriented n) :
    height (metric (realSp γ * g)) v.val = height (metric g) (moveEquiv γ v).val := by
  obtain ⟨_,δ,rfl⟩ := v
  change height _ (plucker δ) = height _ (move γ _).val
  rw [move_plucker,metric_height,metric_height]
  have he : lower δ (realSp γ * g) = lower (δ * γ) g := by
    change ((realSp δ).val * ((realSp γ).val * g.val)).submatrix _ _ =
      (((Int.castRingHom ℝ).mapMatrix (δ.val * γ.val)) * g.val).submatrix _ _
    rw [map_mul,Matrix.mul_assoc]
    rfl
  rw [he]

end RamifiedSiegelSeries.Spherical

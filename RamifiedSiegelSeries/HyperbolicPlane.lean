module

public import RamifiedSiegelSeries.FiniteSum
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.LinearCombination

/-!
# One hyperbolic plane over a finite ring

For a primitive additive character, summation in one vector annihilates
every nonzero Fourier mode. Summation in the remaining vector counts the
kernel of the matrix. This argument uses only additive group cardinalities.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Cardinality of the image of a matrix acting on column vectors. -/
def imageSize (S : Matrix (Fin n) (Fin n) R) : ℕ := Nat.card (Set.range S.mulVecLin)

theorem pair_tensor (x y : Fin n → R) (S : Matrix (Fin n) (Fin n) R) :
    pair (vecMulVec x y) S = x ⬝ᵥ (S *ᵥ y) := by
  simp only [pair, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_comm (y j)]

theorem pair_rankOne (C : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    pair C (vecMulVec v v) = quad C v := by
  rw [quad, ← pair_tensor]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- The test by all symmetric matrices is equivalent to equality of quadratic
functions. The diagonal is tested separately, so no factor of two is cancelled. -/
theorem quad_eq_iff_pair (C D : Matrix (Fin n) (Fin n) R) :
    quad C = quad D ↔ ∀ S : Sym n R, pair C S.val = pair D S.val := by
  constructor
  · intro h S
    have hd (i : Fin n) : C i i = D i i := by
      simpa only [quad, single_dotProduct, one_mul, mulVec_single_one, Matrix.col_apply]
        using congrFun h (Pi.single i 1)
    have hc (i j : Fin n) : C i j + C j i = D i j + D j i := by
      have ht := congrFun h (Pi.single i 1 + Pi.single j 1)
      simp only [quad, Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
        one_mul, mulVec_single_one, Matrix.col_apply, hd i, hd j] at ht
      linear_combination ht
    rw [← sub_eq_zero]
    simp only [pair, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_product']
    apply Finset.sum_involution (fun p _ => p.swap)
    · rintro ⟨i,j⟩ _
      simp only [Prod.fst_swap, Prod.snd_swap, S.property.apply i j]
      linear_combination S.val i j * hc i j
    · rintro ⟨i,j⟩ _ hh he
      have hij : j = i := congrArg Prod.fst he
      subst j
      exact hh (by simp [hd])
    · exact fun _ _ => by simp
    · exact fun _ _ => by simp
  · intro h
    funext v
    have hs : (vecMulVec v v).IsSymm := by
      ext i j
      exact mul_comm (v j) (v i)
    rw [← pair_rankOne, ← pair_rankOne]
    exact h ⟨vecMulVec v v, hs⟩

theorem vanish_of_translation {α : Type*} [Fintype α] (f : α → ℂ)
    (e : α ≃ α) {c : ℂ} (hc : c ≠ 1) (h : ∀ x, f (e x) = c * f x) :
    ∑ x, f x = 0 := by
  have he : c * (∑ x, f x) = ∑ x, f x := by
    rw [Finset.mul_sum]
    exact (sum_congr rfl fun x _ => (h x).symm).trans (Equiv.sum_comp e f)
  exact (mul_eq_zero.mp (show (c-1) * (∑ x, f x) = 0 by rw [sub_mul, he, one_mul, sub_self]))
    |>.resolve_left (sub_ne_zero.mpr hc)

variable [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ}

theorem dot_orthogonality (hψ : Primitive ψ) (v : Fin n → R) :
    (∑ x : Fin n → R, ψ (x ⬝ᵥ v)) =
      if v = 0 then (Fintype.card R : ℂ)^n else 0 := by
  split
  · rename_i hv
    simp [hv, AddChar.map_zero_eq_one]
  · rename_i hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    obtain ⟨a, ha⟩ := hψ _ hi
    apply vanish_of_translation _ (Equiv.addLeft (Pi.single i a)) ha
    intro x
    change ψ ((Pi.single i a + x) ⬝ᵥ v) = _
    rw [add_dotProduct, single_dotProduct, AddChar.map_add_eq_mul]

theorem imageSize_mul_kernel (S : Matrix (Fin n) (Fin n) R) :
    Fintype.card {y : Fin n → R // S *ᵥ y = 0} * imageSize S = Fintype.card R ^ n := by
  rw [← Nat.card_eq_fintype_card]
  trans Nat.card (Fin n → R)
  · exact AddSubgroup.card_ker_mul_card_range S.mulVecLin.toAddMonoidHom
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem hyperbolic_plane (hψ : Primitive ψ) (S : Matrix (Fin n) (Fin n) R) :
    (∑ t : (Fin n → R) × (Fin n → R), ψ (t.1 ⬝ᵥ (S *ᵥ t.2))) =
      (Fintype.card R : ℂ)^(2*n) * (1 / (imageSize S : ℂ)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [dot_orthogonality hψ]
  let r := Fintype.card {y : Fin n → R // S *ᵥ y = 0}
  have hi : (r : ℂ) * imageSize S = (Fintype.card R : ℂ) ^ n := by
    exact_mod_cast imageSize_mul_kernel S
  have hn : (imageSize S : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hi
    exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hi.symm
  have he : (∑ y : Fin n → R, if S *ᵥ y = 0 then (Fintype.card R : ℂ)^n else 0) =
      (r : ℂ) * (Fintype.card R : ℂ)^n := by
    unfold r
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]
  rw [he, ← mul_div_assoc, mul_one, eq_div_iff hn, mul_right_comm, hi,
    two_mul, pow_add]

end RamifiedSiegelSeries.Local

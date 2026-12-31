module

public import RamifiedSiegelSeries.WeylPivot
public import RamifiedSiegelSeries.OpenCell
public import RamifiedSiegelSeries.LongCell

/-! # Standard sections on the whole symplectic group

The open-cell calculation extends to the group by a lower integral
translation with no character factor. The expansion is stated only on
the group since sections on the ambient matrices need not vanish off it.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

theorem open_factorization {A B C D : Matrix (Fin n) (Fin n) F}
    (hg : fromBlocks A B C D ∈ symplecticGroup (Fin n) F) (hc : IsUnit C) :
    ∃ X : Sym n F, ∃ P Q : Matrix (Fin n) (Fin n) F,
      fromBlocks P Q 0 C ∈ symplecticGroup (Fin n) F ∧
      fromBlocks A B C D = fromBlocks P Q 0 C * bigCell X := by
  have he : D = C * (C⁻¹ * D) := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hc), Matrix.one_mul]
  have hs := (symplectic_bottom hg).1
  rw [he, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc C (C⁻¹ * D)] at hs
  have ht : (C⁻¹ * D).IsSymm := by
    apply hc.mul_left_cancel
    apply ((isUnit_transpose C).mpr hc).mul_right_cancel
    rw [Matrix.mul_assoc C (C⁻¹ * D)]
    exact hs
  let X : Sym n F := ⟨C⁻¹ * D, ht⟩
  have hX := long_bigCell_mem X
  have hm : fromBlocks A B C D * (bigCell X)⁻¹ =
      fromBlocks (A*X.val-B) A 0 C := by
    rw [bigCell] at hX ⊢
    rw [long_block_inv hX, fromBlocks_multiply, X.property.eq, transpose_one,
      transpose_neg, neg_neg, transpose_zero]
    simp only [transpose_one, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero, ← sub_eq_add_neg,
      show C * X.val = D from he.symm, sub_self]
  refine ⟨X,_,_,hm ▸ mul_mem hg (long_inv_mem hX),?_⟩
  rw [← hm, Matrix.mul_assoc, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hX), Matrix.mul_one]

theorem move_to_bigCell (hp : algebraMap O F π ≠ 0) {G : Block n F}
    (hg : G ∈ symplecticGroup (Fin n) F) :
    ∃ (X : Sym n F) (z : F), z ≠ 0 ∧ ∀ (χ : F → ℂ) (f : Block n F → ℂ),
      RamifiedSection π 1 χ f → f G = χ z * f (bigCell X) := by
  obtain ⟨A,B,C,D,rfl⟩ : ∃ A B C D, G = fromBlocks A B C D :=
    ⟨_,_,_,_,(fromBlocks_toBlocks G).symm⟩
  obtain ⟨S,hd,hu⟩ := exists_lower_translation hp hg
  have hS := mul_mem hg (lower_symplectic (integralSym F S))
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add] at hS
  obtain ⟨X,P,Q,hp',he⟩ := open_factorization hS hu
  refine ⟨X,_,((isUnit_iff_isUnit_det _).mp hu).ne_zero,fun χ f hf => ?_⟩
  rw [← hf.mul_lower _ S (fun i j => by simpa using hd i j)]
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add, he, hf.2.1 _ _ _ hp']

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

theorem weyl_expansion (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (hf : RamifiedSection π 1 χ f)
    {basis : Fin (n+1) → Block n F → ℂ} (hs : ∀ t, StandardSection π χ t (basis t))
    {G : Block n F} (hg : G ∈ symplecticGroup (Fin n) F) :
    f G = ∑ i, weylValue O f i * basis i G := by
  obtain ⟨X,z,_,he⟩ := move_to_bigCell
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero) hg
  rw [he _ f hf, openCell_expansion hp ht hχ hf hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he _ _ (hs i).1, mul_left_comm]

theorem weyl_linearIndependent (hp : Irreducible π)
    {basis : Fin (n+1) → Block n F → ℂ} (hs : ∀ t, StandardSection π χ t (basis t)) :
    LinearIndependent ℂ (fun i (G : symplecticGroup (Fin n) F) => basis i G.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let w : symplecticGroup (Fin n) F :=
    ⟨(weyl O j).map (algebraMap O F), SymplecticGroup.map_mem (weyl_symplectic O j) _⟩
  have he := congrFun ha w
  rw [Finset.sum_apply] at he
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, fun i => (hs i).weyl_apply hp j,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
  exact he

end RamifiedSiegelSeries.Local

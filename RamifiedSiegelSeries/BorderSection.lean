module

public import RamifiedSiegelSeries.Border
public import RamifiedSiegelSeries.StandardOperator

/-! # Deletion of a nonintegral pivot in the standard Weyl basis -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {m : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
  [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
  {π : O} {χ : F → ℂ} {f : Block (m+1) F → ℂ} {g : Block m F → ℂ}
  {t : Fin (m+1)}

theorem StandardSection.delete_pivot (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (hf : StandardSection π χ t.castSucc f)
    (hg : StandardSection π χ t g) {x : F} (hx : x ∉ Set.range (algebraMap O F)) (S : Sym m F) :
    f (bigCell (border x 0 S)) = χ x * g (bigCell S) := by
  obtain ⟨G,l,v,A,hG,hl,hv,hz,he⟩ := Elim.diagonal_reduction hp ht S
  let w : Fin (m+1) → F := Fin.cons x v
  have hw (i : Fin (m+1)) (hi : i.val < l+1) : w i ∉ Set.range (algebraMap O F) := by
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa [w] using hv i (by simp at hi; omega)
  have hw' (i : Fin (m+1)) (hi : l+1 ≤ i.val) : w i = 0 := by
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i => simpa [w] using hz i (by simp at hi; omega)
  have hB : (border x 0 (congruence (G.map (algebraMap O F)) S)).val =
      diagonal w + (integralSym F (border 0 0 A)).val := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [w, integralSym, he, diagonal_apply, eq_comm (a := (0 : Fin (m+1)))]
  rw [← hf.1.integral_congruence hχ _ (corner_one _ hG), corner_action,
    ← bigCell_mul_unipotent ⟨diagonal w,isSymm_diagonal w⟩ (integralSym F (border 0 0 A)) _ hB,
    hf.1.toSiegel.mul_unipotent, hf.1.diagonal_cell hp (l+1) (by omega) w hw hw',
    ← hg.1.integral_congruence hχ _ hG S,
    ← bigCell_mul_unipotent ⟨diagonal v,isSymm_diagonal v⟩ (integralSym F A) _ he,
    hg.1.toSiegel.mul_unipotent, hg.1.diagonal_cell hp l hl v hv hz,
    hf.weyl_apply hp, hg.weyl_apply hp, Fin.prod_univ_succ]
  simp [w, Fin.ext_iff, hχ.1]

def pivotValue (π : O) (χ : F → ℂ) (r : ℕ) (x : Level π r) : ℂ :=
  χ ((algebraMap O F π ^ r)⁻¹ * algebraMap O F (Quotient.out x))

theorem StandardSection.border_weight (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (hf : StandardSection π χ t.castSucc f)
    (hg : StandardSection π χ t g) (r : ℕ) (x : Level π r) (hx : x ≠ 0)
    (S : Sym m (Level π r)) :
    sectionWeight π f r (border x 0 S) = pivotValue π χ r x * sectionWeight π g r S := by
  let a : O := Quotient.out x
  have ha : residue π r a = x := Quotient.out_eq x
  have hπ : algebraMap O F π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hne : (algebraMap O F π ^ r)⁻¹ * algebraMap O F a ∉ Set.range (algebraMap O F) := by
    rintro ⟨z,hz⟩
    apply hx
    rw [← ha, residue_zero_iff]
    refine ⟨z, IsFractionRing.injective O F ?_⟩
    rw [map_mul, map_pow, hz, mul_inv_cancel_left₀ (pow_ne_zero _ hπ)]
  have hr : reduceSym π r (border a 0 (symRep π r S)) = border x 0 S := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ha]
    rename_i i j
    exact congrArg (fun M : Sym m (Level π r) => M.val i j) (reduceSym_symRep π r S)
  have he : fractionSym F π r (border a 0 (symRep π r S)) =
      border ((algebraMap O F π ^ r)⁻¹ * algebraMap O F a) 0
        (fractionSym F π r (symRep π r S)) := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  rw [← hr, hf.1.toSiegel.sectionWeight_reduce hp.ne_zero, he,
    StandardSection.delete_pivot hp ht hχ hf hg hne]
  rfl

omit [IsDiscreteValuationRing O] in
theorem RamifiedSection.border_shear (hp : Irreducible π)
    (hχ : TameQuadratic π χ) (hf : RamifiedSection π 1 χ f)
    (r : ℕ) (u : Fin m → Level π r) (S : Sym (m+1) (Level π r)) :
    sectionWeight π f r (congruence (Elim.shear (Fin.cons 0 u) 0) S) =
      sectionWeight π f r S := by
  choose v hv using fun i => residue_surjective π r (u i)
  let G := Elim.shear (Fin.cons 0 v) 0
  have he : reduceMatrix π r G = Elim.shear (Fin.cons 0 u) 0 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [reduceMatrix_apply,G,Elim.shear,Matrix.one_apply,apply_ite,hv,vecMulVec_apply,
        eq_comm (a := (0 : Fin (m+1)))]
    split <;> simp_all
  obtain ⟨T,rfl⟩ : ∃ T : Sym (m+1) O, reduceSym π r T = S := ⟨_, reduceSym_symRep _ _ _⟩
  rw [← he, ← reduceSym_congruence, hf.toSiegel.sectionWeight_reduce hp.ne_zero,
    hf.toSiegel.sectionWeight_reduce hp.ne_zero, fractionSym_congruence,
    hf.integral_congruence hχ G (Elim.shear_unit (by simp))]

end RamifiedSiegelSeries.Local

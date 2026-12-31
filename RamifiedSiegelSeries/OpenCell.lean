module

public import RamifiedSiegelSeries.CellReduction
public import RamifiedSiegelSeries.DiagonalCell
public import RamifiedSiegelSeries.WeylEvaluation
public import RamifiedSiegelSeries.SectionGauss

/-!
# Evaluation at every point of the large cell

Integral elementary operations reduce the input to negative diagonal
entries followed by an integral block. The resulting formula depends on
the input, not on the section or the unramified twist.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {χ : F → ℂ} {f : Block n F → ℂ}

def weylValue (O : Type*) [CommRing O] [Algebra O F] (f : Block n F → ℂ) (t : Fin (n+1)) : ℂ :=
  f ((weyl O t).map (algebraMap O F))

theorem RamifiedSection.integral_congruence (hf : RamifiedSection π 1 χ f)
    (hχ : TameQuadratic π χ) (g : Matrix (Fin n) (Fin n) O)
    (hg : IsUnit g) (X : Sym n F) :
    f (bigCell (congruence (g.map (algebraMap O F)) X)) = f (bigCell X) := by
  have hu : IsUnit (g.map (algebraMap O F)) := hg.map (algebraMap O F).mapMatrix
  have hgt := (isUnit_transpose g).mpr hg
  rw [← bigCell_levi _ hu, ← transpose_map, ← map_levi _ _ hgt,
    hf.2.2 _ _ _ _ (levi_symplectic gᵀ hgt) (by simp), hf.toSiegel.levi_mul _ hu, det_transpose,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← mul_assoc, ← sq,
    hχ.2.2.1 _ ((isUnit_iff_isUnit_det _).mp hg), one_mul]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

/-- One chart works simultaneously for every quadratic character and
every section. The scalar is the product of the nonintegral pivots. -/
theorem openCell_coordinates (hp : Irreducible π) (ht : IsUnit (2:O)) (X : Sym n F) :
    ∃ (t : Fin (n+1)) (z : F), z ≠ 0 ∧
      ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
        RamifiedSection π 1 χ f → f (bigCell X) = χ z * weylValue O f t := by
  obtain ⟨g,l,v,A,hg,hl,hv,hz,he⟩ := Elim.diagonal_reduction hp ht X
  refine ⟨⟨n-l,by omega⟩,∏ i : Fin n, if i.val < l then v i else 1, ?_, fun χ f hχ hf => ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split
    · rename_i hi
      exact fun h => hv i hi ⟨0, by rw [h, map_zero]⟩
    · exact one_ne_zero
  · rw [← hf.integral_congruence hχ g hg X,
      ← bigCell_mul_unipotent ⟨diagonal v, isSymm_diagonal v⟩ (integralSym F A) _ he,
      hf.toSiegel.mul_unipotent]
    exact hf.diagonal_cell hp l hl v hv hz

theorem openCell_expansion (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (hf : RamifiedSection π 1 χ f)
    {basis : Fin (n+1) → Block n F → ℂ} (hs : ∀ t, StandardSection π χ t (basis t))
    (X : Sym n F) :
    f (bigCell X) = ∑ i, weylValue O f i * basis i (bigCell X) := by
  obtain ⟨t,z,_,h⟩ := openCell_coordinates hp ht X
  rw [h _ _ hχ hf, Finset.sum_eq_single t]
  · rw [h _ _ hχ (hs t).1, weylValue, weylValue, (hs t).2.1, mul_one, mul_comm]
  · intro i _ hi
    rw [h _ _ hχ (hs i).1, weylValue, weylValue, (hs i).weyl_apply hp t,
      ite_eq_right (Ne.symm hi), mul_zero, mul_zero]
  · simp

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.GunjiCount
public import RamifiedSiegelSeries.UnitRow
public import RamifiedSiegelSeries.CellReduction
public import RamifiedSiegelSeries.SectionWeights

/-!
# The finite Gaussian weight is the generating section

Integral congruence acts by a bijection on the vectors in a quadratic
average. Applying the open-cell reduction to a lift of the finite matrix
leaves a diagonal matrix modulo π^r. On that diagonal the two weights
satisfy the same single-pivot recursion.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Matrix
open scoped Classical

variable {n r : ℕ}

theorem formMean_congruence {R : Type*} [CommRing R] [Fintype R]
    (φ : AddChar R ℂ) (g : Matrix (Fin n) (Fin n) R) (hg : IsUnit g) (S : Sym n R) (d : R) :
    formMean φ (congruence g S) d = formMean φ S d := by
  have hi : Function.Injective (gᵀ.mulVec) := by
    obtain ⟨u,hu⟩ := (isUnit_transpose g).mpr hg
    rw [← hu]
    apply Function.LeftInverse.injective (g := (↑u⁻¹ : Matrix (Fin n) (Fin n) R).mulVec)
    intro v
    rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  unfold formMean
  congr 1
  refine Fintype.sum_bijective gᵀ.mulVec (Finite.injective_iff_bijective.mp hi) _ _ fun v => ?_
  simp only [quad,congruence,← mulVec_mulVec]
  rw [dotProduct_mulVec,mulVec_transpose]

theorem gunjiWeight_congruence {R : Type*} [CommRing R] [Fintype R]
    (φ : AddChar R ℂ) (π : R) (a : ℕ) (g : Matrix (Fin n) (Fin n) R)
    (hg : IsUnit g) (S : Sym n R) :
    gunjiWeight φ π a (congruence g S) = gunjiWeight φ π a S := by
  simp only [gunjiWeight,formMean_congruence φ g hg]

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {χ : F → ℂ}

theorem finite_diagonal (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (S : Sym n (Level π r)) :
    ∃ g : Matrix (Fin n) (Fin n) O, IsUnit g ∧ ∃ d : Fin n → Level π r,
      congruence (reduceMatrix π r g) S = ⟨diagonal d,isSymm_diagonal _⟩ := by
  let B := symRep π r S
  obtain ⟨g,_,v,A,hg,_,_,_,he⟩ := Elim.diagonal_reduction hp ht (fractionSym F π r B)
  let T := congruence g B
  have hT : reduceSym π r T = congruence (reduceMatrix π r g) S := by
    rw [show T = congruence g (symRep π r S) from rfl,reduceSym_congruence,reduceSym_symRep]
  refine ⟨g,hg,fun i => (reduceSym π r T).val i i,?_⟩
  rw [← hT]
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  by_cases hij : i = j
  · subst j
    exact (diagonal_apply_eq _ _).symm
  change _ = diagonal (fun i => (reduceSym π r T).val i i) i j
  rw [diagonal_apply_ne _ hij]
  have e := congrArg (fun M => M i j) he
  rw [← fractionSym_congruence, fractionSym_apply, Matrix.add_apply, diagonal_apply_ne _ hij,
    zero_add, Matrix.map_apply] at e
  have hn : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  refine (residue_zero_iff π r (T.val i j)).mpr ⟨A.val i j,IsFractionRing.injective O F ?_⟩
  rw [map_mul,map_pow,← e,mul_inv_cancel_left₀ (pow_ne_zero _ hn)]

variable [∀ k, Fintype (Level π k)] (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ) (a : ℕ)
    (hv : (χ (algebraMap O F π))⁻¹ = (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+1))

include hp ht hχ hv

private theorem gunji_diagonal (d : Fin n → Level π r) :
    gunjiWeight (hψ.level r) (residue π r π) a ⟨diagonal d,isSymm_diagonal _⟩ =
    sectionWeight π (generator π χ (rankOneGauss hψ χ (-1)) n) r
      ⟨diagonal d,isSymm_diagonal _⟩ := by
  induction n with
  | zero =>
    rw [gunjiWeight_empty,sectionWeight]
    have he (X : Sym 0 F) : X = ⟨diagonal 0,isSymm_diagonal _⟩ :=
      Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [he (fractionSym F π r _),generator_diag hp hχ _ _ 0 le_rfl
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)]
    simp [hχ.one]
  | succ n ih =>
    let e : Fin n → Level π r := fun i => d i.succ
    let S : Sym n (Level π r) := ⟨diagonal e,isSymm_diagonal _⟩
    have he : (⟨diagonal d,isSymm_diagonal _⟩ : Sym (n+1) (Level π r)) =
        border (d 0) 0 S := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [diagonal_apply,S,e]
      exact fun h => ((Fin.succ_ne_zero _) h.symm).elim
    rw [he,generator_weight hp ht hχ,← gunji_pivot hp ht hψ hχ a hv,← ih e]
    change _ = _ * gunjiWeight _ _ _ S
    simp only [gunjiWeight,formMean_border,one_mul,neg_one_mul,mul_pow]
    ring

theorem gunji_weight (S : Sym n (Level π r)) :
    gunjiWeight (hψ.level r) (residue π r π) a S =
      sectionWeight π (generator π χ (rankOneGauss hψ χ (-1)) n) r S := by
  obtain ⟨g,hg,d,hd⟩ := finite_diagonal F hp ht S
  let G := reduceMatrix π r g
  have hG : IsUnit G := hg.map (residue π r).mapMatrix
  have hw : sectionWeight π (generator π χ (rankOneGauss hψ χ (-1)) n) r (congruence G S) =
      sectionWeight π (generator π χ (rankOneGauss hψ χ (-1)) n) r S := by
    have hf := generator_ramified hp hχ (rankOneGauss hψ χ (-1)) n
    rw [← reduceSym_symRep π r S,show G = reduceMatrix π r g from rfl,
      ← reduceSym_congruence,hf.toSiegel.sectionWeight_reduce hp.ne_zero,
      hf.toSiegel.sectionWeight_reduce hp.ne_zero,fractionSym_congruence,
      hf.integral_congruence hχ g hg]
  rw [← hw,← gunjiWeight_congruence _ _ _ G hG S]
  unfold G
  rw [hd,gunji_diagonal hp ht hψ hχ a hv]

end RamifiedSiegelSeries.Local

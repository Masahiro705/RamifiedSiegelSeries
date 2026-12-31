module

public import RamifiedSiegelSeries.GunjiWeight
public import RamifiedSiegelSeries.WeylPartition

/-!
# Counting nonzero pivots over the finite quotient

Use only finite matrices to define the stratum. The number of nonzero
entries after diagonalization is independent of the chosen congruence.
To see this, evaluate the generating section first on the diagonal and
then in simultaneous open-cell coordinates. Its values at 1 and 2 recover
the number of nonintegral pivots without dividing by a Gauss sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset
open scoped Classical

variable {n r : ℕ}

/-- The diagonal count uses all nonzero entries, including nonunits. -/
def GunjiRank {R : Type*} [CommRing R] (S : Sym n R) (k : ℕ) : Prop :=
  ∃ g : Matrix (Fin n) (Fin n) R, IsUnit g ∧ ∃ d : Fin n → R,
    congruence g S = ⟨diagonal d,isSymm_diagonal _⟩ ∧
    (∑ i, if d i = 0 then 0 else 1) = k

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ}

namespace GunjiRank

omit [IsFractionRing O F] in
private theorem lift (hp : Irreducible π)
    (g : Matrix (Fin n) (Fin n) (Level π r)) (hg : IsUnit g) :
    ∃ G : Matrix (Fin n) (Fin n) O, IsUnit G ∧ reduceMatrix π r G = g := by
  cases r with
  | zero =>
    let := levelZero_subsingleton π
    exact ⟨1,isUnit_one,Subsingleton.elim _ _⟩
  | succ r =>
    let G := g.map (Function.surjInv (residue_surjective π (r+1)))
    have he : reduceMatrix π (r+1) G = g := by
      exact Matrix.ext fun i j => Function.surjInv_eq (residue_surjective π (r+1)) (g i j)
    refine ⟨G,(isUnit_iff_isUnit_det G).mpr (unit_of_first_ne hp ?_),he⟩
    let : Nontrivial (Level π 1) := Ideal.Quotient.nontrivial_iff.mpr (by
      rw [pow_one, ← hp.maximalIdeal_eq]
      exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top)
    have hdet : IsUnit (residue π (r+1) G.det) := by
      rw [RingHom.map_det]
      exact (isUnit_iff_isUnit_det _).mp (he.symm ▸ hg : IsUnit (reduceMatrix π (r+1) G))
    exact (hdet.map (firstResidue π r)).ne_zero

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hχ : TameQuadratic π χ)

include hp hχ

private theorem generator_congr (Y : ℂ) (S : Sym n (Level π r))
    (g : Matrix (Fin n) (Fin n) (Level π r)) (hg : IsUnit g) :
    sectionWeight π (generator π χ Y n) r (congruence g S) =
      sectionWeight π (generator π χ Y n) r S := by
  obtain ⟨G,hG,rfl⟩ := lift hp g hg
  have hf := generator_ramified hp hχ Y n
  rw [← reduceSym_symRep π r S,← reduceSym_congruence,
    hf.toSiegel.sectionWeight_reduce hp.ne_zero,hf.toSiegel.sectionWeight_reduce hp.ne_zero,
    fractionSym_congruence,hf.integral_congruence hχ G hG]

include ht

private theorem generator_diagonal (Y : ℂ) (d : Fin n → Level π r) :
    sectionWeight π (generator π χ Y n) r ⟨diagonal d,isSymm_diagonal _⟩ =
      Y^(∑ i, if d i = 0 then 0 else 1 : ℕ) *
      sectionWeight π (generator π χ 1 n) r ⟨diagonal d,isSymm_diagonal _⟩ := by
  induction n with
  | zero =>
    have he (X : Sym 0 F) : X = ⟨diagonal 0,isSymm_diagonal _⟩ :=
      Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    unfold sectionWeight
    rw [he (fractionSym F π r _)]
    simp only [generator_diag hp hχ _ _ 0 le_rfl (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i),Fintype.sum_empty,pow_zero,one_mul]
  | succ n ih =>
    let e : Fin n → Level π r := fun i => d i.succ
    let S : Sym n (Level π r) := ⟨diagonal e,isSymm_diagonal _⟩
    have he : (⟨diagonal d,isSymm_diagonal _⟩ : Sym (n+1) (Level π r)) =
        border (d 0) 0 S := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [diagonal_apply,S,e,eq_comm (a := (0 : Fin (n+1)))]
    rw [he,generator_weight hp ht hχ,generator_weight hp ht hχ,Fin.sum_univ_succ,pow_add]
    unfold S
    rw [ih e]
    by_cases h : d 0 = 0 <;> simp only [h,ite_true,ite_false,pow_zero,pow_one,e] <;> ring

private theorem coordinates (S : Sym n (Level π r)) :
    ∃ (s : Fin (n+1)) (w : ℂ), w ≠ 0 ∧
      (∀ t, sectionWeight π (standardSection π χ t) r S = if s = t then w else 0) ∧
      (∀ Y, sectionWeight π (generator π χ Y n) r S = Y^(n-s.val) * w) := by
  obtain ⟨s,z,hz,h⟩ := openCell_coordinates hp ht (fractionSym F π r (symRep π r S))
  refine ⟨s,χ z,hχ.nonzero hz,?_,?_⟩
  · intro t
    rw [sectionWeight,h _ _ hχ (standardSection_tame hp hχ t).1,weylValue,
      (standardSection_tame hp hχ t).weyl_apply hp s,mul_ite,mul_one,mul_zero]
  · intro Y
    rw [sectionWeight,h _ _ hχ (generator_ramified hp hχ Y _),weylValue,generator]
    simp only [fun t => (standardSection_tame hp hχ t).weyl_apply hp s,
      mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,mul_comm (χ z)]

theorem weights (S : Sym n (Level π r)) :
    ∃ (s : Fin (n+1)) (w : ℂ), w ≠ 0 ∧
      (∀ t, sectionWeight π (standardSection π χ t) r S = if s = t then w else 0) ∧
      (∀ Y, sectionWeight π (generator π χ Y n) r S = Y^(n-s.val) * w) ∧
      (∀ k, GunjiRank S k ↔ k = n-s.val) := by
  obtain ⟨s,w,hw,h₁,h₂⟩ := coordinates hp ht hχ S
  refine ⟨s,w,hw,h₁,h₂,?_⟩
  have hc (g : Matrix (Fin n) (Fin n) (Level π r)) (hg : IsUnit g)
      (d : Fin n → Level π r) (hd : congruence g S = ⟨diagonal d,isSymm_diagonal _⟩) :
      (∑ i, if d i = 0 then 0 else 1 : ℕ) = n-s.val := by
    have H := generator_diagonal hp ht hχ 2 d
    rw [← hd,generator_congr hp hχ _ S _ hg,generator_congr hp hχ _ S _ hg,
      h₂,h₂,one_pow,one_mul] at H
    have hi : StrictMono fun i : ℕ => (2 : ℝ)^i :=
      fun _ _ h => pow_lt_pow_right₀ (by norm_num) h
    apply hi.injective
    apply Complex.ofReal_injective
    simpa using (mul_right_cancel₀ hw H).symm
  intro k
  constructor
  · rintro ⟨g,hg,d,hd,rfl⟩
    exact hc g hg d hd
  · rintro rfl
    obtain ⟨g,hg,d,hd⟩ := finite_diagonal F hp ht S
    have hG : IsUnit (reduceMatrix π r g) := hg.map (residue π r).mapMatrix
    exact ⟨_,hG,d,hd,hc _ hG d hd⟩

theorem support_iff (S : Sym n (Level π r)) (t : Fin (n+1)) :
    GunjiRank S (n-t.val) ↔ sectionWeight π (standardSection π χ t) r S ≠ 0 := by
  obtain ⟨s,w,hw,hs,_,hk⟩ := weights hp ht hχ S
  rw [hk,hs]
  split <;> simp_all
  omega

theorem mask (S : Sym n (Level π r)) (Y : ℂ) (t : Fin (n+1)) :
    (if GunjiRank S (n-t.val) then sectionWeight π (generator π χ Y n) r S else 0) =
      Y^(n-t.val) * sectionWeight π (standardSection π χ t) r S := by
  obtain ⟨s,w,_,hs,hy,hk⟩ := weights hp ht hχ S
  rw [hs,hy]
  by_cases h : s = t
  · subst s; simp [hk]
  · have H : ¬ GunjiRank S (n-t.val) := by rw [hk]; omega
    simp [H,h]

end GunjiRank
end RamifiedSiegelSeries.Local

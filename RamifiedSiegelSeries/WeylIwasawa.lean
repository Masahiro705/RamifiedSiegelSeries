module

public import RamifiedSiegelSeries.WeylPartition

/-! # Iwasawa decomposition

Constant characters give the characteristic functions of the Weyl cells.
Their nonvanishing on the diagonal chart gives the decomposition without
assuming any nontrivial character exists.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O}

theorem weyl_cover (hp : Irreducible π) (ht : IsUnit (2:O))
    {G : Block n F} (hg : G ∈ symplecticGroup (Fin n) F) :
    ∃! t, InStandardCell π t G := by
  obtain ⟨X,z,_,h₁⟩ := move_to_bigCell
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero) hg
  obtain ⟨g,l,v,A,hg,hl,hv,hz,he⟩ := Elim.diagonal_reduction hp ht X
  let t : Fin (n+1) := ⟨n-l,by omega⟩
  let f : Block n F → ℂ := standardSection π (fun _ => 1) t
  have hs : StandardSection π (fun _ => 1) t f :=
    standardSection_standard hp.not_isUnit (by constructor <;> intros <;> simp)
      (by intros; rfl) (by intros; simp) t
  have hu : IsUnit (g.map (algebraMap O F)) := hg.map (algebraMap O F).mapMatrix
  have hgt := (isUnit_transpose g).mpr hg
  have hc : f (bigCell (congruence (g.map (algebraMap O F)) X)) = f (bigCell X) := by
    rw [← bigCell_levi _ hu, ← transpose_map, ← map_levi _ _ hgt,
      hs.1.2.2 _ _ _ _ (levi_symplectic gᵀ hgt) (by simp), hs.1.toSiegel.levi_mul _ hu,
      one_mul, one_mul]
  have hd : InStandardCell π t G := by
    apply hs.2.2
    rw [h₁ _ _ hs.1, ← hc,
      ← bigCell_mul_unipotent ⟨diagonal v, isSymm_diagonal v⟩ (integralSym F A) _ he,
      hs.1.toSiegel.mul_unipotent, hs.1.diagonal_cell hp l hl v hv hz, hs.2.1, one_mul, one_mul]
    exact one_ne_zero
  exact ⟨t,hd,fun _ h => h.index_unique hp hd⟩

theorem iwasawa (hp : Irreducible π) (ht : IsUnit (2:O))
    {G : Block n F} (hg : G ∈ symplecticGroup (Fin n) F) :
    ∃ (A B D : Matrix (Fin n) (Fin n) F) (K : Block n O),
      fromBlocks A B 0 D ∈ symplecticGroup (Fin n) F ∧ K ∈ symplecticGroup (Fin n) O ∧
      G = fromBlocks A B 0 D * K.map (algebraMap O F) := by
  obtain ⟨t,⟨A,B,D,a,b,c,d,hp',hk,_,_,he⟩,_⟩ := weyl_cover hp ht hg
  exact ⟨A,B,D,_,hp',mul_mem (weyl_symplectic O t) hk,
    by rw [he, Matrix.map_mul, Matrix.mul_assoc]⟩

end RamifiedSiegelSeries.Local

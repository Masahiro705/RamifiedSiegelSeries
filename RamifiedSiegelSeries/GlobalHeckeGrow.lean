module

public import RamifiedSiegelSeries.WeylIwasawa
public import RamifiedSiegelSeries.Border

/-!
# Restriction of standard sections to a smaller symplectic group

Adding an initial hyperbolic plane on which the matrix acts as the identity
preserves the index of its Weyl cell and both determinant factors. This
makes restriction compatible with the normalized basis, including the zero
values at indices larger than the dimension of the smaller group.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

theorem corner_add (x y : R) (A B : Matrix (Fin n) (Fin n) R) :
    Local.corner x A + Local.corner y B = Local.corner (x+y) (A+B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Local.corner]

theorem corner_sub (x y : R) (A B : Matrix (Fin n) (Fin n) R) :
    Local.corner x A - Local.corner y B = Local.corner (x-y) (A-B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Local.corner]

theorem corner_neg (x : R) (A : Matrix (Fin n) (Fin n) R) :
    -Local.corner x A = Local.corner (-x) (-A) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Local.corner]

theorem corner_transpose (x : R) (A : Matrix (Fin n) (Fin n) R) :
    (Local.corner x A)ᵀ = Local.corner x Aᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Local.corner]

theorem corner_zero (R : Type*) [CommRing R] (n : ℕ) :
    Local.corner (0:R) (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Local.corner]

theorem corner_identity (R : Type*) [CommRing R] (n : ℕ) :
    Local.corner (1:R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Local.corner,Matrix.one_apply,eq_comm (a := (0 : Fin (n+1)))]

theorem corner_map {K : Type*} [CommRing K] (f : R →+* K) (x : R)
    (A : Matrix (Fin n) (Fin n) R) :
    (Local.corner x A).map f = Local.corner (f x) (A.map f) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Local.corner]

theorem corner_det (A : Matrix (Fin n) (Fin n) R) :
    (Local.corner 1 A).det = A.det := by
  rw [det_succ_row_zero,Fin.sum_univ_succ]
  simp [Local.corner]
  rfl

def grow (g : Block n R) : Block (n+1) R :=
  fromBlocks (Local.corner 1 g.toBlocks₁₁) (Local.corner 0 g.toBlocks₁₂)
    (Local.corner 0 g.toBlocks₂₁) (Local.corner 1 g.toBlocks₂₂)

theorem grow_blocks (A B C D : Matrix (Fin n) (Fin n) R) :
    grow (fromBlocks A B C D) =
      fromBlocks (Local.corner 1 A) (Local.corner 0 B) (Local.corner 0 C) (Local.corner 1 D) :=
  rfl

theorem grow_mul (g k : Block n R) : grow (g*k) = grow g * grow k := by
  rw [← fromBlocks_toBlocks g,← fromBlocks_toBlocks k,fromBlocks_multiply]
  simp [grow_blocks,fromBlocks_multiply,corner_mul,corner_add]

theorem grow_map {K : Type*} [CommRing K] (f : R →+* K) (g : Block n R) :
    grow (g.map f) = (grow g).map f := by
  rw [← fromBlocks_toBlocks g,fromBlocks_map,grow_blocks,grow_blocks,fromBlocks_map]
  simp [corner_map]

theorem grow_mem {g : Block n R} (hg : g ∈ symplecticGroup (Fin n) R) :
    grow g ∈ symplecticGroup (Fin (n+1)) R := by
  rw [← fromBlocks_toBlocks g] at hg ⊢
  rw [SymplecticGroup.fromBlocks_mem_iff] at hg
  rw [grow_blocks,SymplecticGroup.fromBlocks_mem_iff]
  simp only [corner_transpose,corner_mul,corner_sub,hg.1,hg.2.1,hg.2.2,one_mul,
    zero_mul,sub_zero,corner_identity,and_self]

theorem grow_weyl (R : Type*) [CommRing R] (t : Fin (n+1)) :
    grow (weyl R t) = weyl R t.castSucc := by
  let J (m : ℕ) := diagonal (fun i : Fin m => if i.val + t.val < m then (0:R) else 1)
  have e : Local.corner 0 (J n) = J (n+1) := by
    unfold J
    rw [corner_diag]
    refine congrArg diagonal (funext fun i => ?_)
    cases i using Fin.cases <;> simp [show t.val < n+1 from t.isLt]
    split_ifs <;> first | rfl | omega
  change grow (fromBlocks (1-J n) (-(J n)) (J n) (1-J n)) =
    fromBlocks (1-J (n+1)) (-(J (n+1))) (J (n+1)) (1-J (n+1))
  rw [grow_blocks,← e,← corner_identity R n,corner_sub,corner_neg,sub_zero,neg_zero]

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} {χ : F → ℂ}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] in
theorem grow_transport {x : Block n F} {t : Fin (n+1)} {z : ℂ}
    (h : Transports π χ x ((weyl O t).map (algebraMap O F)) z) :
    Transports π χ (grow x) ((weyl O t.castSucc).map (algebraMap O F)) z := by
  obtain ⟨P,Q,D,a,b,c,d,hp,hk,hc,rfl,rfl⟩ := h
  have h' := grow_mem hp
  rw [grow_blocks,corner_zero] at h'
  have k' := grow_mem hk
  rw [grow_blocks] at k'
  refine ⟨_,_,_,_,_,_,_,h',k',?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Local.corner,hc]
  · rw [grow_mul,grow_mul,grow_map,grow_map,grow_blocks,grow_blocks,
      corner_zero,grow_weyl]
  · rw [corner_det,corner_det]

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)

include hp ht hm hn hq in
theorem grow_value {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F)
    (i : Fin (n+2)) :
    standardSection π χ i (grow g) =
      if h : i.val ≤ n then standardSection π χ ⟨i.val,by omega⟩ g else 0 := by
  obtain ⟨t,htg,_⟩ := weyl_cover hp ht hg
  obtain ⟨z,hz⟩ := htg.transports χ
  have hw := standardSection_value hp.not_isUnit hm hn hq hz
  have hv := standardSection_value hp.not_isUnit hm hn hq (grow_transport hz)
  by_cases hi : i = t.castSucc
  · subst i
    rw [dite_eq_left (show t.castSucc.val ≤ n from Nat.le_of_lt_succ t.isLt),hv]
    exact hw.symm
  have hv' : InStandardCell π t.castSucc (grow g) := by
    obtain ⟨P,Q,D,a,b,c,d,hp',hk,hc,he,_⟩ := grow_transport hz
    exact ⟨P,Q,D,a,b,c,d,hp',hk,hc,(long_level_units hp.not_isUnit hk hc 0).2,he⟩
  have he : standardSection π χ i (grow g) = 0 := by
    by_contra h
    exact hi (((standardSection_standard hp.not_isUnit hm hn hq i).2.2 _ h).index_unique hp hv')
  rw [he]
  split
  · rename_i hi'
    symm
    by_contra h
    have h' := ((standardSection_standard hp.not_isUnit hm hn hq _).2.2 _ h).index_unique hp htg
    exact hi (Fin.ext (congrArg (@Fin.val (n+1)) h'))
  · rfl

end RamifiedSiegelSeries.GlobalHecke

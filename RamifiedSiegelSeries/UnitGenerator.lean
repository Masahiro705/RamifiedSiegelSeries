module

public import RamifiedSiegelSeries.ExplicitDifference

/-! # Simultaneous generation of all the Weyl coefficients

The exponent of Y records the number of nonintegral pivots.
Adjoining a zero pivot has weight one, and a nonintegral pivot
has weight Y times the inducing character.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset
open scoped Classical

variable {n m : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ}

def generator (π : O) (χ : F → ℂ) (Y : ℂ) (n : ℕ) (g : Block n F) : ℂ :=
  ∑ t : Fin (n+1), Y^(n-t.val) * standardSection π χ t g

theorem generator_ramified (hp : Irreducible π) (hχ : TameQuadratic π χ) (Y : ℂ) (n : ℕ) :
    RamifiedSection π 1 χ (generator π χ Y n) := by
  refine ⟨fun a h => hχ.2.1 a (by simpa using h), ?_, ?_⟩
  · intro A B D h x
    simp only [generator,mul_sum]
    exact sum_congr rfl fun t _ => by
      rw [(standardSection_tame hp hχ t).1.2.1 _ _ _ h,mul_left_comm]
  · intro A B C D h hd x
    simp only [generator,mul_sum]
    exact sum_congr rfl fun t _ => by
      rw [(standardSection_tame hp hχ t).1.2.2 _ _ _ _ h hd,mul_left_comm]

theorem generator_diag (hp : Irreducible π) (hχ : TameQuadratic π χ) (Y : ℂ)
    (v : Fin n → F) (l : ℕ) (hl : l ≤ n)
    (hv : ∀ i : Fin n, i.val < l → v i ∉ Set.range (algebraMap O F))
    (hz : ∀ i : Fin n, l ≤ i.val → v i = 0) :
    generator π χ Y n (bigCell ⟨diagonal v,isSymm_diagonal v⟩) =
      χ (∏ i, if v i = 0 then 1 else v i) * Y^l := by
  have he (i : Fin n) : (if i.val < l then v i else 1) = (if v i = 0 then 1 else v i) := by
    by_cases hi : i.val < l
    · have hn : v i ≠ 0 := fun h => hv i hi ⟨0,by rw [map_zero,h]⟩
      simp [hi,hn]
    simp [hi,hz i (not_lt.mp hi)]
  rw [(generator_ramified hp hχ Y n).diagonal_cell hp l hl v hv hz]
  simp only [he,generator,fun t => (standardSection_tame hp hχ t).weyl_apply hp,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,Nat.sub_sub_self hl]

theorem generator_swap (hp : Irreducible π) (hχ : TameQuadratic π χ) (Y : ℂ)
    (v : Fin n → F) (e : Equiv.Perm (Fin n)) :
    generator π χ Y n (bigCell ⟨diagonal v,isSymm_diagonal v⟩) =
      generator π χ Y n (bigCell ⟨diagonal (v ∘ e),isSymm_diagonal _⟩) := by
  let G := e.permMatrix O
  have hg : IsUnit G := by
    exact ⟨⟨G,(e⁻¹).permMatrix O,by rw [show G = e.permMatrix O from rfl, ← permMatrix_mul,
      inv_mul_cancel,permMatrix_one],by rw [show G = e.permMatrix O from rfl, ← permMatrix_mul,
      mul_inv_cancel,permMatrix_one]⟩,rfl⟩
  have h (i j : Fin n) : (algebraMap O F) (G i j) = if e i = j then 1 else 0 := by
    simp [G,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,apply_ite,eq_comm]
  rw [← (generator_ramified hp hχ Y n).integral_congruence hχ G hg]
  congr 2
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  simp [congruence,Matrix.mul_apply,h,ite_mul,mul_ite,diagonal_apply,eq_comm]
  split <;> simp_all

theorem generator_border (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (Y : ℂ) {x : F}
    (hx : x ≠ 0 → x ∉ Set.range (algebraMap O F)) (S : Sym m F) :
    generator π χ Y (m+1) (bigCell (border x 0 S)) =
      (if x = 0 then 1 else χ x * Y) * generator π χ Y m (bigCell S) := by
  obtain ⟨G,l,v,A,hG,hl,hv,hz,he⟩ := Elim.diagonal_reduction hp ht S
  let w : Fin (m+1) → F := Fin.cons x v
  have hB : (border x 0 (congruence (G.map (algebraMap O F)) S)).val =
      diagonal w + (integralSym F (border 0 0 A)).val := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [w,integralSym,he,diagonal_apply,eq_comm (a := (0 : Fin (m+1)))]
  have hf := generator_ramified hp hχ Y (m+1)
  have hg := generator_ramified hp hχ Y m
  rw [← hf.integral_congruence hχ _ (corner_one _ hG), corner_action,
    ← bigCell_mul_unipotent ⟨diagonal w,isSymm_diagonal w⟩ (integralSym F (border 0 0 A)) _ hB,
    hf.toSiegel.mul_unipotent, ← hg.integral_congruence hχ _ hG S,
    ← bigCell_mul_unipotent ⟨diagonal v,isSymm_diagonal v⟩ (integralSym F A) _ he,
    hg.toSiegel.mul_unipotent, generator_diag hp hχ _ v l hl hv hz]
  split
  · rename_i hx0
    let j : Fin (m+1) := ⟨l,by omega⟩
    let e := Equiv.swap (0 : Fin (m+1)) j
    have hpack (i : Fin (m+1)) : (e i ≠ 0 ∧ (e i).val ≤ l) ↔ i.val < l := by
      by_cases h : i = 0
      · subst i
        simp [e,j,Fin.ext_iff]
      by_cases h' : i = j
      · subst i
        simp [e,j]
      have hh : i.val ≠ l := fun q => h' (Fin.ext q)
      rw [show e i = i from Equiv.swap_apply_of_ne_of_ne h h']
      omega
    have h₁ (i : Fin (m+1)) (hi : i.val < l) :
        (w ∘ e) i ∉ Set.range (algebraMap O F) := by
      obtain ⟨a,b⟩ := (hpack i).mpr hi
      obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero a
      rw [Function.comp_apply,← hk]
      rw [← hk,Fin.val_succ] at b
      simpa [w] using hv k (by omega)
    have h₂ (i : Fin (m+1)) (hi : l ≤ i.val) : (w ∘ e) i = 0 := by
      have hh := mt (hpack i).mp (not_lt.mpr hi)
      rw [Function.comp_apply]
      cases he' : e i using Fin.cases with
      | zero => simp [w,hx0]
      | succ k =>
        simp [he'] at hh
        simpa [w] using hz k (by omega)
    rw [generator_swap hp hχ Y w e,generator_diag hp hχ _ _ l (by omega) h₁ h₂]
    simp only [Function.comp_apply]
    rw [
      Equiv.prod_comp e (fun i => if w i = 0 then 1 else w i), Fin.prod_univ_succ]
    simp [w,hx0]
  · rename_i hn
    have h₁ (i : Fin (m+1)) (hi : i.val < l+1) : w i ∉ Set.range (algebraMap O F) := by
      cases i using Fin.cases with
      | zero => exact hx hn
      | succ i => simpa [w] using hv i (by simp at hi; omega)
    have h₂ (i : Fin (m+1)) (hi : l+1 ≤ i.val) : w i = 0 := by
      cases i using Fin.cases with
      | zero => simp at hi
      | succ i => simpa [w] using hz i (by simp at hi; omega)
    rw [generator_diag hp hχ _ _ (l+1) (by omega) h₁ h₂,Fin.prod_univ_succ]
    simp only [w,Fin.cons_zero,Fin.cons_succ,ite_eq_right hn,hχ.1,pow_succ]
    ring

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.GlobalCompareFrame
public import RamifiedSiegelSeries.GlobalPluckerCoset
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Coprime symmetric pairs and integral Siegel parabolic cosets

Primitivity is expressed by the common divisors of the maximal minors.
It is equivalent to having an integral right inverse. In particular it
already implies full row rank. Quotienting symmetric primitive pairs by
simultaneous integral change of basis gives exactly the coset index.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Comparison

variable {n : ℕ}

/-- Any common divisor of the maximal minors divides one. Using ordered
choices also includes the zero determinants of repeated columns. -/
def CoprimeMinors (M : Frame n) : Prop :=
  ∀ d : ℤ, (∀ j : Choice n, d ∣ (M.submatrix id j).det) → d ∣ 1

/-- Denominators that can be cleared in a right inverse. -/
private def clearIdeal (M : Frame n) : Ideal ℤ where
  carrier := {d | ∃ K : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ, M * K = d • (1 : Sq n)}
  zero_mem' := ⟨0,by rw [Matrix.mul_zero,zero_smul]⟩
  add_mem' := by
    rintro a b ⟨K,hK⟩ ⟨L,hL⟩
    exact ⟨K+L,by rw [Matrix.mul_add,hK,hL,add_smul]⟩
  smul_mem' := by
    rintro a b ⟨K,hK⟩
    exact ⟨a • K,by rw [Matrix.mul_smul,hK,smul_smul,smul_eq_mul]⟩

private theorem minor_mem (M : Frame n) (j : Choice n) :
    (M.submatrix id j).det ∈ clearIdeal M := by
  let P := (1 : Mat n ℤ).submatrix (Equiv.refl _) j
  have h : M * P = M.submatrix id j := mul_submatrix_one (Equiv.refl _) j M
  exact ⟨P * (M.submatrix id j).adjugate,by rw [← Matrix.mul_assoc,h,mul_adjugate]⟩

theorem coprimeMinors_iff (M : Frame n) :
    CoprimeMinors M ↔ ∃ K : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ, M * K = 1 := by
  constructor
  · intro h
    have h1 : (1 : ℤ) ∈ clearIdeal M := by
      rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
      exact h _ fun j => (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp (minor_mem M j)
    obtain ⟨K,hK⟩ := h1
    exact ⟨K,by simpa only [one_smul] using hK⟩
  · rintro ⟨K,hK⟩ d hd
    have h := det_minor_mul M K id
    rw [hK,submatrix_id_id,det_one] at h
    rw [h]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hd j) _

/-- A primitive row frame (C D) satisfying CDᵀ = DCᵀ. -/
@[ext] structure CoprimePair (n : ℕ) where
  C : Sq n
  D : Sq n
  symm : C * Dᵀ = D * Cᵀ
  primitive : CoprimeMinors (fromCols C D)

namespace CoprimePair

theorem full_rank (p : CoprimePair n) : (fromCols p.C p.D).rank = n := by
  obtain ⟨K,hK⟩ := (coprimeMinors_iff _).mp p.primitive
  have h := Matrix.rank_mul_le_left (fromCols p.C p.D) K
  rw [hK,Matrix.rank_one,Fintype.card_fin] at h
  exact le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _)) h

/-- Simultaneous change of basis by an element of GL(n,ℤ). -/
def basisSetoid (n : ℕ) : Setoid (CoprimePair n) where
  r p q := ∃ U : (Sq n)ˣ, q.C = U.val * p.C ∧ q.D = U.val * p.D
  iseqv := by
    constructor
    · intro p
      exact ⟨1,by simp,by simp⟩
    · rintro p q ⟨U,hC,hD⟩
      exact ⟨U⁻¹,by rw [hC,← Matrix.mul_assoc,U.inv_mul,Matrix.one_mul],
        by rw [hD,← Matrix.mul_assoc,U.inv_mul,Matrix.one_mul]⟩
    · rintro p q r ⟨U,hC,hD⟩ ⟨V,hC',hD'⟩
      exact ⟨V*U,by rw [hC',hC,← Matrix.mul_assoc]; rfl,
        by rw [hD',hD,← Matrix.mul_assoc]; rfl⟩

abbrev Classes (n : ℕ) := Quotient (basisSetoid n)

def bottom (γ : Sp n ℤ) : CoprimePair n where
  C := γ.val.toBlocks₂₁
  D := γ.val.toBlocks₂₂
  symm := by
    have ht := SymplecticGroup.transpose_mem γ.property
    rw [← fromBlocks_toBlocks γ.val,fromBlocks_transpose,SymplecticGroup.fromBlocks_mem_iff] at ht
    simpa only [transpose_transpose] using ht.2.1
  primitive := by
    have he : fromCols γ.val.toBlocks₂₁ γ.val.toBlocks₂₂ =
        γ.val.submatrix Sum.inr id := fromCols_toCols _
    rw [he]
    intro d hd
    have h := plucker_mul γ γ⁻¹ Sum.inr
    rw [mul_inv_cancel,plucker_identity] at h
    rw [h]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hd j) _

theorem bottom_surjective : Function.Surjective (bottom (n := n)) := by
  intro p
  obtain ⟨K,hK⟩ := (coprimeMinors_iff _).mp p.primitive
  have hz : fromCols p.C p.D * J _ ℤ * (fromCols p.C p.D)ᵀ = (0 : Sq n) := by
    simp only [J,fromCols_mul_fromBlocks,Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,
      zero_add,add_zero,transpose_fromCols,fromCols_mul_fromRows,Matrix.neg_mul,p.symm,
      add_neg_cancel]
  obtain ⟨δ,hδ⟩ := complete_frame _ _ hK hz
  refine ⟨δ,CoprimePair.ext ?_ ?_⟩
  · exact congrArg (fun A : Frame n => A.submatrix id Sum.inl) hδ
  · exact congrArg (fun A : Frame n => A.submatrix id Sum.inr) hδ

theorem coset_iff_basis (γ δ : Sp n ℤ) :
    (Quotient.mk _ γ : Coset n) = Quotient.mk _ δ ↔
      (basisSetoid n).r (bottom γ) (bottom δ) := by
  rw [coset_iff,plucker_eq_or_neg_iff]
  constructor
  · intro h
    let g := δ * γ⁻¹
    have hc : g.val.toBlocks₂₁ = 0 := h
    obtain ⟨U,hU⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (parabolic_unit g hc)
    have hδ : δ.val = fromBlocks g.val.toBlocks₁₁ g.val.toBlocks₁₂ 0 g.val.toBlocks₂₂ *
        fromBlocks γ.val.toBlocks₁₁ γ.val.toBlocks₁₂ γ.val.toBlocks₂₁ γ.val.toBlocks₂₂ := by
      rw [← hc,fromBlocks_toBlocks,fromBlocks_toBlocks]
      change δ.val = (δ * γ⁻¹ * γ).val
      rw [inv_mul_cancel_right]
    refine ⟨U,?_⟩
    simp only [bottom,hδ,fromBlocks_multiply,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,
      Matrix.zero_mul,zero_add,hU,and_self]
  · rintro ⟨U,hC,hD⟩
    obtain ⟨a,ha⟩ := (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
    apply (plucker_eq_unit_iff δ γ).mp
    refine ⟨a,funext fun j => ?_⟩
    have h : δ.val.submatrix Sum.inr j = U.val * γ.val.submatrix Sum.inr j := by
      ext i k
      simp only [submatrix_apply,Matrix.mul_apply]
      cases j k with
      | inl l => exact congrArg (fun A : Sq n => A i l) hC
      | inr l => exact congrArg (fun A : Sq n => A i l) hD
    rw [plucker,h,det_mul,Pi.smul_apply,smul_eq_mul,ha]
    rfl

/-- The matrix pair index and the coset index count exactly the same terms. -/
def cosetEquiv : Coset n ≃ Classes n :=
  Equiv.ofBijective (fun c => Quotient.mk (basisSetoid n) (bottom c.out)) (by
    constructor
    · intro c d he
      have h := (coset_iff_basis c.out d.out).mpr (Quotient.exact he)
      simpa only [Quotient.out_eq] using h
    · intro q
      induction q using Quotient.inductionOn with
      | h p =>
        obtain ⟨γ,rfl⟩ := bottom_surjective p
        let c : Coset n := Quotient.mk _ γ
        exact ⟨c,Quotient.sound ((coset_iff_basis _ _).mp (Quotient.out_eq c))⟩)

end CoprimePair
end RamifiedSiegelSeries.Spherical

module

public import RamifiedSiegelSeries.WeylSection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Moving a symplectic matrix to the open cell

A diagonal lower translation with a prescribed nonzero entry strictly
enlarges the image of a singular bottom left block. Repeating, or
equivalently maximizing the rank, reaches the open cell using only
lower translations of level π. The argument works in characteristic two.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {F : Type*} [Field F] {A B C D : Matrix (Fin n) (Fin n) F}

theorem symplectic_bottom (hg : fromBlocks A B C D ∈ symplecticGroup (Fin n) F) :
    C*Dᵀ = D*Cᵀ ∧ A*Dᵀ - B*Cᵀ = 1 := by
  have ht := SymplecticGroup.transpose_mem hg
  rw [fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at ht
  simpa only [transpose_transpose] using ht.2

theorem lower_translation_rank (hg : fromBlocks A B C D ∈ symplecticGroup (Fin n) F)
    (hc : ¬ IsUnit C) {p : F} (hp : p ≠ 0) :
    ∃ i : Fin n, C.rank < (C + D * single i i p).rank := by
  have hker : ¬ Cᵀ.mulVecLin.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot, coe_mulVecLin, mulVec_injective_iff_isUnit, isUnit_transpose]
    exact hc
  rw [ker_mulVecLin_eq_bot_iff] at hker
  push Not at hker
  obtain ⟨v,hv,hne⟩ := hker
  let w := Dᵀ *ᵥ v
  obtain ⟨he,he'⟩ := symplectic_bottom hg
  have hw : C *ᵥ w = 0 := by
    unfold w
    rw [mulVec_mulVec, he, ← mulVec_mulVec, hv, mulVec_zero]
  have hw' : w ≠ 0 := by
    intro hz
    apply hne
    rw [← one_mulVec v, ← he', sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv,
      show Dᵀ *ᵥ v = 0 from hz, mulVec_zero, mulVec_zero, sub_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw'
  change w i ≠ 0 at hi
  refine ⟨i, ?_⟩
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · rintro _ ⟨z,rfl⟩
    let z' := z - (z i / w i) • w
    have hi' : z' i = 0 := by
      simp [z', div_mul_cancel₀ _ hi]
    have h₀ : single i i p *ᵥ z' = 0 := by
      rw [single_mulVec, hi', mul_zero]
      exact Function.update_eq_self _ _
    refine ⟨z', ?_⟩
    rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, h₀, mulVec_zero, add_zero]
    simp [z', mulVec_sub, mulVec_smul, hw]
  · intro hle
    obtain ⟨z,hz⟩ := hle (LinearMap.mem_range_self (C + D * single i i p).mulVecLin w)
    have hx := congrArg (fun y => v ⬝ᵥ y) hz
    simp only [mulVecLin_apply, add_mulVec, hw, zero_add, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, hv, zero_dotProduct, single_mulVec] at hx
    change (0 : F) = w ⬝ᵥ Pi.single i (p * w i) at hx
    rw [dotProduct_single] at hx
    exact (mul_ne_zero hi (mul_ne_zero hp hi)) hx.symm

variable {O : Type*} [CommRing O] [Algebra O F] {π : O}

theorem exists_lower_translation (hp : algebraMap O F π ≠ 0)
    (hg : fromBlocks A B C D ∈ symplecticGroup (Fin n) F) :
    ∃ S : Sym n O, (∀ i j, π ∣ S.val i j) ∧ IsUnit (C + D * (integralSym F S).val) := by
  classical
  let r (S : Sym n O) := (C + D * (integralSym F S).val).rank
  let P (k : ℕ) := ∃ S : Sym n O, (∀ i j, π ∣ S.val i j) ∧ r S = k
  have hb (S : Sym n O) : r S ≤ n := by simpa [r] using
    (C + D * (integralSym F S).val).rank_le_card_width
  let T : Sym n O := ⟨0,transpose_zero⟩
  obtain ⟨S,hd,hr⟩ := Nat.findGreatest_spec (P := P) (hb T)
    (show P (r T) from ⟨T,fun _ _ => dvd_zero _,rfl⟩)
  refine ⟨S,hd,?_⟩
  by_contra hn
  have hS := mul_mem hg (lower_symplectic (integralSym F S))
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add] at hS
  obtain ⟨i,hi⟩ := lower_translation_rank hS hn hp
  let S' : Sym n O := ⟨S.val + single i i π, S.property.add (transpose_single _ _ _)⟩
  have hd' (j k : Fin n) : π ∣ S'.val j k := by
    refine dvd_add (hd _ _) ?_
    rw [single_apply]
    split <;> simp
  have he : (integralSym F S').val = (integralSym F S).val + single i i (algebraMap O F π) := by
    change (algebraMap O F).mapMatrix (S.val + single i i π) = _
    rw [map_add, RingHom.mapMatrix_apply _ (single _ _ _), Matrix.map_single]
    rfl
  have hge := Nat.le_findGreatest (P := P) (hb S') ⟨S',hd',rfl⟩
  rw [← hr] at hge
  unfold r at hge
  rw [he, Matrix.mul_add, ← add_assoc] at hge
  exact hi.not_ge hge

end RamifiedSiegelSeries.Local

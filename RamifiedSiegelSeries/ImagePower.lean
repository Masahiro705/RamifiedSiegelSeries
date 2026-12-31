module

public import RamifiedSiegelSeries.LevelQuotient
public import RamifiedSiegelSeries.HyperbolicPlane
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Image cardinalities over principal power quotients

A nonzero finite module killed by a power of π contains a copy of the
residue field. Passing to the quotient and repeating gives the cardinality
as a power of the residue cardinality. This applies to the image of any
matrix at a finite level, including the zero level.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] {π : O} {k n : ℕ}

private theorem killed_exists {M : Type*} [AddCommGroup M] [Module O M]
    (x : M) (hx : x ≠ 0) (h : π ^ k • x = 0) :
    ∃ y : M, y ≠ 0 ∧ π • y = 0 := by
  induction k generalizing x with
  | zero => simp [hx] at h
  | succ k ih =>
    by_cases he : π • x = 0
    · exact ⟨x, hx, he⟩
    · exact ih (π • x) he (by rw [← mul_smul, ← pow_succ]; exact h)

private theorem residue_copy {M : Type*} [AddCommGroup M] [Module O M]
    (hm : (Ideal.span {π}).IsMaximal) (y : M) (hy : y ≠ 0) (he : π • y = 0) :
    ∃ U : Submodule O M, Nontrivial U ∧ Nat.card U = Nat.card (Level π 1) := by
  let f : O →ₗ[O] M := (LinearMap.id : O →ₗ[O] O).smulRight y
  have h1 : f 1 = y := by simp [f]
  have hk : Ideal.span {π} = LinearMap.ker f := by
    apply hm.eq_of_le
    · intro ht
      have hmem : (1 : O) ∈ LinearMap.ker f := ht.symm ▸ Submodule.mem_top
      exact hy (h1.symm.trans (LinearMap.mem_ker.mp hmem))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr he))
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · refine ⟨⟨⟨y, 1, h1⟩, 0, fun hh => hy ?_⟩⟩
    exact congrArg Subtype.val hh
  · rw [← Nat.card_congr f.quotKerEquivRange.toEquiv]
    unfold Level
    rw [pow_one, hk]

/-- The cardinality of a finite module killed by a power of π is a power
of the residue cardinality, provided π generates a maximal ideal. -/
theorem module_card_power (hm : (Ideal.span {π}).IsMaximal)
    (M : Type*) [AddCommGroup M] [Module O M] [Finite M]
    (h : ∀ x : M, π ^ k • x = 0) :
    ∃ l : ℕ, Nat.card M = Nat.card (Level π 1) ^ l := by
  induction hdim : Nat.card M using Nat.strong_induction_on generalizing M with
  | ind d ih =>
    cases subsingleton_or_nontrivial M with
    | inl hs => exact ⟨0, by rw [← hdim, Nat.card_unique, pow_zero]⟩
    | inr hn =>
      obtain ⟨x, hx⟩ := exists_ne (0 : M)
      obtain ⟨y, hy, he⟩ := killed_exists x hx (h x)
      obtain ⟨U, hU, hc⟩ := residue_copy hm y hy he
      have ht : 1 < Nat.card U := by
        let := Fintype.ofFinite U
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card
      have : Finite (M ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
      have hd : Nat.card (M ⧸ U) < d := by
        rw [← hdim, Submodule.card_eq_card_quotient_mul_card U]
        simpa using Nat.mul_lt_mul_of_pos_right ht (Nat.card_pos (α := M ⧸ U))
      have hq (v : M ⧸ U) : π ^ k • v = 0 := by
        obtain ⟨z, rfl⟩ := U.mkQ_surjective v
        rw [← map_smul, h, map_zero]
      obtain ⟨l, hl⟩ := ih _ hd (M ⧸ U) hq rfl
      exact ⟨l+1, by rw [← hdim, Submodule.card_eq_card_quotient_mul_card U, hc, hl, pow_succ']⟩

/-- Every matrix at level k has image size a power of the residue cardinality. -/
theorem imageSize_power [Finite (Level π k)] (hm : (Ideal.span {π}).IsMaximal)
    (S : Matrix (Fin n) (Fin n) (Level π k)) :
    ∃ l : ℕ, imageSize S = Nat.card (Level π 1) ^ l := by
  apply module_card_power (k := k) hm (LinearMap.range S.mulVecLin)
  intro x
  apply Subtype.ext
  funext i
  change residue π k (π ^ k) * x.val i = 0
  rw [map_pow, residue_pow_zero, zero_mul]

end RamifiedSiegelSeries.Local

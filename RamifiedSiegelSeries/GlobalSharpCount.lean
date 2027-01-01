module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith

/-!
# Counting rational symmetric graphs by denominator type

For each denominator lattice choose a Smith basis.  Record the values modulo one
of every row in that basis.  The key is that this record already determines the
denominator lattice, hence also the chosen basis.  Symmetry bounds the number
of choices for the record by the index to the power `n`, without separately
counting subgroups, automorphisms or perfect pairings.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Module

variable {n : ℕ}

/-- Integral vectors in the domain whose image is integral. -/
def denLattice (R : Matrix (Fin n) (Fin n) ℚ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {x | ∀ j, ∃ z : ℤ, ((fun i => (x i : ℚ)) ᵥ* R) j = (z : ℚ)}
  zero_mem' := by
    intro j
    exact ⟨0, by simp [vecMul,dotProduct]⟩
  add_mem' := by
    intro x y hx hy j
    obtain ⟨a,ha⟩ := hx j
    obtain ⟨b,hb⟩ := hy j
    refine ⟨a+b,?_⟩
    simp only [Pi.add_apply,Int.cast_add,← ha,← hb,vecMul,dotProduct,add_mul,
      Finset.sum_add_distrib]
  smul_mem' := by
    intro a x hx j
    obtain ⟨z,hz⟩ := hx j
    refine ⟨a*z,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,← hz,vecMul,dotProduct,
      Finset.mul_sum,mul_assoc]

theorem mem_denLattice {R : Matrix (Fin n) (Fin n) ℚ} {x : Fin n → ℤ} :
    x ∈ denLattice R ↔ ∀ j, ∃ z : ℤ, ((fun i => (x i : ℚ)) ᵥ* R) j = (z : ℚ) :=
  Iff.rfl

namespace Denominator

abbrev V (n : ℕ) := Fin n → ℤ

theorem full (L : Submodule ℤ (V n)) (h : L.toAddSubgroup.index ≠ 0) :
    Module.finrank ℤ L = Module.finrank ℤ (V n) := by
  apply (Submodule.finiteQuotient_iff L).mp
  exact (Nat.card_ne_zero.mp (show Nat.card (V n ⧸ L) ≠ 0 from h)).2

private def basis (L : Submodule ℤ (V n)) (h : L.toAddSubgroup.index ≠ 0) :
    Basis (Fin n) ℤ (V n) :=
  Submodule.smithNormalFormTopBasis (Pi.basisFun ℤ (Fin n)) (full L h)

def coeff (L : Submodule ℤ (V n)) (h : L.toAddSubgroup.index ≠ 0) :
    Fin n → ℕ :=
  fun i => (Submodule.smithNormalFormCoeffs (Pi.basisFun ℤ (Fin n)) (full L h) i).natAbs

private theorem coeff_pos (L : Submodule ℤ (V n)) (h : L.toAddSubgroup.index ≠ 0)
    (i : Fin n) : 0 < coeff L h i :=
  Int.natAbs_pos.mpr (Submodule.smithNormalFormCoeffs_ne_zero _ _ i)

private theorem coeff_mul_mem (L : Submodule ℤ (V n)) (h : L.toAddSubgroup.index ≠ 0)
    (i : Fin n) : (coeff L h i : ℤ) • basis L h i ∈ L := by
  let a := Submodule.smithNormalFormCoeffs (Pi.basisFun ℤ (Fin n)) (full L h) i
  have ha : a • basis L h i ∈ L := by
    unfold a basis
    rw [← Submodule.smithNormalFormBotBasis_def]
    exact SetLike.coe_mem _
  change (a.natAbs : ℤ) • basis L h i ∈ L
  rw [Int.natCast_natAbs]
  rcases le_total 0 a with h' | h'
  · rwa [abs_of_nonneg h']
  · rw [abs_of_nonpos h', neg_smul]
    exact L.neg_mem ha

end Denominator
open Denominator

/-- The absolute values of the Smith coefficients of the denominator lattice. -/
def denType (R : Matrix (Fin n) (Fin n) ℚ) : Fin n → ℕ :=
  if h : (denLattice R).toAddSubgroup.index ≠ 0 then coeff (denLattice R) h else 0

theorem denType_prod (R : Matrix (Fin n) (Fin n) ℚ)
    (hm : (denLattice R).toAddSubgroup.index ≠ 0) :
    (∏ i, denType R i) = (denLattice R).toAddSubgroup.index := by
  change _ = Nat.card (V n ⧸ denLattice R)
  rw [denType, dite_eq_left hm, Nat.card_congr ((denLattice R).quotientEquivPiZMod
    (Pi.basisFun ℤ (Fin n)) (full _ hm)).toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod, coeff]


namespace Denominator

/-- An integral test vector evaluates a row of the rational matrix. -/
private def test (v : Fin n → ℚ) : V n →ₗ[ℤ] ℚ where
  toFun y := v ⬝ᵥ (fun i => (y i : ℚ))
  map_add' := by
    intro x y
    simp [dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro z x
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Int.cast_mul,RingHom.id_apply,
      zsmul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem test_single (v : Fin n → ℚ) (i : Fin n) :
    test v (Pi.single i 1) = v i := by
  change v ⬝ᵥ _ = _
  simp [dotProduct,Pi.single_apply]

private theorem test_fract (v w : Fin n → ℚ) (b : Basis (Fin n) ℤ (V n))
    (h : ∀ j, Int.fract (test v (b j)) = Int.fract (test w (b j))) (y : V n) :
    Int.fract (test v y) = Int.fract (test w y) := by
  choose z hz using fun i => Int.fract_eq_fract.mp (h i)
  apply Int.fract_eq_fract.mpr
  refine ⟨∑ i, b.repr y i * z i,?_⟩
  conv_lhs =>
    rw [← b.sum_repr y, map_sum, map_sum, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, zsmul_eq_mul, zsmul_eq_mul, ← mul_sub, hz]

private theorem test_integral (v : Fin n → ℚ) (b : Basis (Fin n) ℤ (V n)) :
    (∀ i, ∃ z : ℤ, v i = z) ↔ ∀ i, Int.fract (test v (b i)) = 0 := by
  constructor
  · intro h i
    choose z hz using h
    apply Int.fract_eq_zero_iff.mpr
    refine ⟨∑ j, z j * b i j,?_⟩
    change _ = v ⬝ᵥ _
    simp [dotProduct,hz]
  · intro h i
    have hz : ∀ y : V n, test 0 y = 0 := fun y => zero_dotProduct (fun i => (y i : ℚ))
    have hi := test_fract v 0 b (fun j => by rw [hz, Int.fract_zero,h]) (Pi.single i 1)
    rw [hz, Int.fract_zero,test_single] at hi
    obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp hi
    exact ⟨z,hz.symm⟩

private def digit (R : Matrix (Fin n) (Fin n) ℚ)
    (h : (denLattice R).toAddSubgroup.index ≠ 0) (i j : Fin n) : ℚ :=
  Int.fract (test (R i) (basis (denLattice R) h j))

private theorem recover_lattice (R S : Matrix (Fin n) (Fin n) ℚ)
    (hr : (denLattice R).toAddSubgroup.index ≠ 0)
    (hs : (denLattice S).toAddSubgroup.index ≠ 0)
    (he : ∀ i j, digit R hr i j = digit S hs i j) :
    denLattice R = denLattice S := by
  let b := basis (denLattice R) hr
  let c := basis (denLattice S) hs
  ext x
  rw [mem_denLattice, mem_denLattice, test_integral _ b, test_integral _ c]
  apply forall_congr'
  intro j
  suffices h :
      Int.fract (test ((fun i => (x i : ℚ)) ᵥ* R) (b j)) =
      Int.fract (test ((fun i => (x i : ℚ)) ᵥ* S) (c j)) by rw [h]
  choose z hz using fun i => Int.fract_eq_fract.mp (he i j)
  apply Int.fract_eq_fract.mpr
  refine ⟨∑ i, x i * z i,?_⟩
  change ((fun i => (x i : ℚ)) ᵥ* R) ⬝ᵥ _ - ((fun i => (x i : ℚ)) ᵥ* S) ⬝ᵥ _ = _
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← dotProduct_sub]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((x i : ℚ) * ·) (hz i)

private theorem recover_entries (R S : Matrix (Fin n) (Fin n) ℚ)
    (hr : (denLattice R).toAddSubgroup.index ≠ 0)
    (hs : (denLattice S).toAddSubgroup.index ≠ 0)
    (he : ∀ i j, digit R hr i j = digit S hs i j)
    (hf : ∀ i j, ⌊R i j⌋ = ⌊S i j⌋) : R = S := by
  have hL := recover_lattice R S hr hs he
  have hb : basis (denLattice R) hr = basis (denLattice S) hs := by
    congr
  ext i j
  have h := test_fract (R i) (S i) (basis (denLattice R) hr)
    (fun k => by simpa only [digit,hb] using he i k) (Pi.single j 1)
  rw [test_single,test_single] at h
  exact (Int.floor_add_fract (R i j)).symm.trans
    (by rw [hf, h, Int.floor_add_fract])


private theorem digit_fin (R : Matrix (Fin n) (Fin n) ℚ)
    (hr : (denLattice R).toAddSubgroup.index ≠ 0) (hs : R.IsSymm)
    (d : Fin n → ℕ) (hd : denType R = d) (i j : Fin n) :
    ∃ k : Fin (d j), (k.val : ℚ) = (d j : ℚ) * digit R hr i j := by
  let b := basis (denLattice R) hr
  have hdc : d = coeff (denLattice R) hr := by
    rw [← hd, denType, dite_eq_left hr]
  have hpos : 0 < (d j : ℚ) := by
    rw [hdc]
    exact_mod_cast coeff_pos _ _ _
  have hmem : (d j : ℤ) • b j ∈ denLattice R := by
    rw [hdc]
    exact coeff_mul_mem _ _ _
  obtain ⟨z,hz⟩ := mem_denLattice.mp hmem i
  have he : (d j : ℚ) * test (R i) (b j) = z := by
    have hx : test (R i) ((d j : ℤ) • b j) = z := by
      change (R *ᵥ (fun k => (((d j : ℤ) • b j) k : ℚ))) i = _
      rw [← vecMul_transpose, hs.eq]
      exact hz
    rw [map_smul, zsmul_eq_mul, Int.cast_natCast] at hx
    exact hx
  let a := z - (d j : ℤ) * ⌊test (R i) (b j)⌋
  have ha : (a : ℚ) = (d j : ℚ) * digit R hr i j := by
    unfold a digit Int.fract
    push_cast
    rw [mul_sub,← he]
  have ha0 : 0 ≤ a := by
    have h : (0 : ℚ) ≤ a := ha ▸ mul_nonneg hpos.le (Int.fract_nonneg _)
    exact_mod_cast h
  have ha1 : a < (d j : ℤ) := by
    have h : (a : ℚ) < d j := by
      rw [ha]
      exact mul_lt_of_lt_one_right hpos (Int.fract_lt_one _)
    exact_mod_cast h
  refine ⟨⟨a.toNat,(Int.toNat_lt ha0).mpr ha1⟩,?_⟩
  change (a.toNat : ℚ) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0, ha]

private theorem floor_fin (q : ℚ) (B : ℕ) (h : |q| ≤ (B : ℚ)) :
    ∃ k : Fin (2*B+1), (k.val : ℤ) = ⌊q⌋ + (B : ℤ) := by
  have hl : -(B : ℤ) ≤ ⌊q⌋ := by
    rw [Int.le_floor]
    push_cast
    exact (abs_le.mp h).1
  have hu : ⌊q⌋ ≤ (B : ℤ) := by simpa using Int.floor_mono (abs_le.mp h).2
  exact ⟨⟨(⌊q⌋ + (B : ℤ)).toNat,by omega⟩,by dsimp; omega⟩

end Denominator

/-- The Smith type and a bounded integer part give a uniform counting bound. -/
theorem denType_count (B : ℕ) (d : Fin n → ℕ)
    (S : Finset (Matrix (Fin n) (Fin n) ℚ))
    (hS : ∀ R ∈ S, R.IsSymm ∧ (∀ i j, |R i j| ≤ (B : ℚ)) ∧
      (denLattice R).toAddSubgroup.index ≠ 0 ∧ denType R = d) :
    S.card ≤ (2*B+1)^(n*n) * (∏ i, d i)^n := by
  classical
  have ht (R : ↥S) := hS R.val R.property
  choose f hf using fun (R : ↥S) (i j : Fin n) =>
    floor_fin _ _ ((ht R).2.1 i j)
  choose g hg using fun (R : ↥S) (i j : Fin n) =>
    digit_fin R.val (ht R).2.2.1 (ht R).1 d (ht R).2.2.2 i j
  let code := fun R : ↥S => (f R, g R)
  have hinj : Function.Injective code := by
    intro R T e
    obtain ⟨ef,eg⟩ : f R = f T ∧ g R = g T := Prod.mk.inj e
    apply Subtype.ext
    apply recover_entries R.val T.val (ht R).2.2.1 (ht T).2.2.1
    · intro i j
      have hne : (d j : ℚ) ≠ 0 := by
        have := (g R i j).isLt
        exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt this))
      apply mul_left_cancel₀ hne
      rw [← hg R i j, ← hg T i j, eg]
    · intro i j
      apply add_right_cancel (b := (B : ℤ))
      rw [← hf R i j, ← hf T i j, ef]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_pi] at hc
  simpa only [Fintype.card_fin, ← pow_mul] using hc

end RamifiedSiegelSeries.Spherical

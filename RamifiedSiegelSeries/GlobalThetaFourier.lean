module

public import RamifiedSiegelSeries.GlobalThetaCode
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The binary Fourier transform and the self-dual MacWilliams identity -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Finset
open scoped Classical

variable {d k : ℕ}

def binarySign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private theorem cases_bit (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := a.val_lt
  have hh : a.val = 0 ∨ a.val = 1 := by omega
  exact hh.imp (fun h => (ZMod.val_eq_zero _).mp h) (fun h => by
    simpa [h] using (ZMod.natCast_zmod_val a).symm)

theorem binarySign_add (a b : ZMod 2) :
    binarySign (a+b) = binarySign a * binarySign b := by
  rcases cases_bit a with rfl|rfl <;> rcases cases_bit b with rfl|rfl <;>
    simp [binarySign,show (1 : ZMod 2)+1=0 by decide]

theorem binarySign_sum (x : Word d) :
    binarySign (∑ i, x i) = ∏ i, binarySign (x i) := by
  let f : Multiplicative (ZMod 2) →* ℂ :=
    ⟨⟨fun x => binarySign x.toAdd,by change binarySign 0 = 1; rfl⟩,fun _ _ => binarySign_add _ _⟩
  have hh := map_prod f (fun i => Multiplicative.ofAdd (x i)) univ
  rw [← ofAdd_sum] at hh
  exact hh

def dualBit (f : ZMod 2 → ℂ) (a : ZMod 2) := ∑ b, binarySign (a*b) * f b

theorem dualBit_eq (f : ZMod 2 → ℂ) (a : ZMod 2) :
    dualBit f a = if a = 0 then f 0 + f 1 else f 0 - f 1 := by
  have h : (univ : Finset (ZMod 2)) = {0,1} := by decide
  rcases cases_bit a with rfl|rfl <;> simp [dualBit,h,binarySign,sub_eq_add_neg]

def enumerator (D : AddSubgroup (Word d)) (f : ZMod 2 → ℂ) :=
  ∑ x : D, ∏ i, f (x.val i)

variable (D : AddSubgroup (Word d))
    (hd : ∀ y, y ∈ D ↔ ∀ x ∈ D, ∑ i, x i * y i = 0)
include hd

theorem code_orthogonal (y : Word d) :
    ∑ x : D, binarySign (∑ i, x.val i * y i) =
      if y ∈ D then (Nat.card D : ℂ) else 0 := by
  by_cases hy : y ∈ D
  · simp [hy,(hd y).mp hy _ (Subtype.property _),binarySign,Nat.card_eq_fintype_card]
  rw [ite_eq_right hy]
  have h := mt (hd y).mpr hy
  push Not at h
  obtain ⟨u,hu,hne⟩ := h
  let f (x : D) := binarySign (∑ i, x.val i * y i)
  have hf (x : D) : f (Equiv.addLeft (⟨u,hu⟩ : D) x) = -f x := by
    change binarySign (∑ i, (u i+x.val i) * y i) = -f x
    simp only [add_mul,sum_add_distrib,binarySign_add]
    rw [show binarySign (∑ i, u i * y i) = -1 from ite_eq_right hne,neg_one_mul]
  have he := Equiv.sum_comp (Equiv.addLeft (⟨u,hu⟩ : D)) f
  simp_rw [hf,sum_neg_distrib] at he
  change ∑ x, f x = 0
  linear_combination -he / 2

theorem macWilliams (f : ZMod 2 → ℂ) :
    enumerator D (dualBit f) = Nat.card D * enumerator D f := by
  have he (x : D) : (∏ i, dualBit f (x.val i)) =
      ∑ y : Word d, binarySign (∑ i, x.val i * y i) * ∏ i, f (y i) := by
    unfold dualBit
    rw [Fintype.prod_sum]
    simp only [prod_mul_distrib,binarySign_sum]
  rw [enumerator]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_mul,code_orthogonal D hd,ite_mul,zero_mul]
  rw [← sum_filter,sum_subtype _ (by simp : ∀ y, y ∈ univ.filter (· ∈ D) ↔ y ∈ D)]
  exact (Finset.mul_sum _ _ _).symm

theorem code_card_sq : (Nat.card D)^2 = 2^d := by
  have he := macWilliams D hd (fun _ => 1)
  have h (x : D) : (∏ i, dualBit (fun _ => 1) (x.val i)) =
      if x = 0 then (2:ℂ)^d else 0 := by
    by_cases hx : x = 0
    · simp [hx,dualBit_eq,one_add_one_eq_two]
    rw [ite_eq_right hx]
    have : ∃ i, x.val i ≠ 0 := by
      by_contra! h
      exact hx (Subtype.ext (funext h))
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by simp [dualBit_eq,hi])
  simp only [enumerator,h,sum_ite_eq',mem_univ,ite_true,prod_const_one,sum_const,card_univ,
    nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,← sq] at he
  exact_mod_cast he.symm

end RamifiedSiegelSeries.Elliptic

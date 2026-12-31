module

public import RamifiedSiegelSeries.GlobalThetaCode
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Explicit families of doubly even self-dual codes

The transvection in the all-ones vector fixes words of even weight
and complements words of odd weight. For lengths divisible by four
its graph is doubly even. Self-adjointness and involutivity identify
the orthogonal complement of this graph. The case of four input bits
is the extended Hamming code of length eight.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Finset

def TypeII.ofLength {d k : ℕ} (h : d = 2*k) (C : AddSubgroup (Word d))
    (he : ∀ x ∈ C, 4 ∣ wt x)
    (hd : ∀ y, y ∈ C ↔ ∀ x ∈ C, ∑ i, x i * y i = 0)
    (hc : Nat.card C = 2^k) : TypeII k := by
  subst d
  exact ⟨C, he, hd, hc⟩

namespace Binary
variable {m n k : ℕ}

def fst (x : Word (m+n)) : Word m := fun i => x (Fin.castAdd n i)
def snd (x : Word (m+n)) : Word n := fun i => x (Fin.natAdd m i)

@[simp] theorem fst_append (x : Word m) (y : Word n) : fst (Fin.append x y) = x := by
  funext i
  simp [fst]

@[simp] theorem snd_append (x : Word m) (y : Word n) : snd (Fin.append x y) = y := by
  funext i
  simp [snd]

@[simp] theorem append_fst_snd (x : Word (m+n)) : Fin.append (fst x) (snd x) = x :=
  Fin.append_castAdd_natAdd

theorem wt_split (x : Word (m+n)) : wt x = wt (fst x) + wt (snd x) :=
  Fin.sum_univ_add _

theorem dot_split (x y : Word (m+n)) : (∑ i, x i * y i) =
    (∑ i, fst x i * fst y i) + (∑ i, snd x i * snd y i) :=
  Fin.sum_univ_add _

def tau (x : Word k) : Word k := fun i => x i + ∑ j, x j

theorem tau_involutive (h : 4 ∣ k) (x : Word k) : tau (tau x) = x := by
  have hk := (ZMod.natCast_eq_zero_iff k 2).mpr (dvd_trans (by decide : 2 ∣ 4) h)
  funext i
  simp [tau,sum_add_distrib,nsmul_eq_mul,hk,add_assoc,CharTwo.add_self_eq_zero]

theorem tau_adjoint (x y : Word k) :
    (∑ i, tau x i * y i) = ∑ i, x i * tau y i := by
  simp only [tau,add_mul,mul_add,sum_add_distrib,← mul_sum,← sum_mul]

theorem tau_weight (h : 4 ∣ k) (x : Word k) : 4 ∣ wt x + wt (tau x) := by
  by_cases hp : ∑ i, x i = 0
  · have he : 2 ∣ wt x := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [wt] using hp)
    rw [show tau x = x by funext; simp [tau,hp]]
    omega
  have h1 : ∑ i, x i = 1 :=
    (show ∀ u : ZMod 2, u ≠ 0 → u = 1 by decide) _ hp
  have hc : ∀ u : ZMod 2, u.val + (u+1).val = 1 := by decide
  unfold wt
  rw [← sum_add_distrib]
  simpa [tau,h1,hc] using h

def graph (k : ℕ) : AddSubgroup (Word (k+k)) where
  carrier := {x | snd x = tau (fst x)}
  zero_mem' := by
    show snd (0 : Word (k+k)) = tau (fst (0 : Word (k+k)))
    funext i
    simp [fst,snd,tau]
  add_mem' {x y} (hx : snd x = tau (fst x)) (hy : snd y = tau (fst y)) := by
    change snd x + snd y = tau (fst x + fst y)
    rw [hx,hy]
    funext i
    simp only [tau,Pi.add_apply,sum_add_distrib]
    ac_rfl
  neg_mem' {x} (hx : snd x = tau (fst x)) := by
    change -snd x = tau (-fst x)
    rw [hx]
    funext i
    simp [tau,add_comm]

theorem mem_graph {x : Word (k+k)} : x ∈ graph k ↔ snd x = tau (fst x) := Iff.rfl

theorem graph_even (h : 4 ∣ k) (x : Word (k+k)) (hx : x ∈ graph k) :
    4 ∣ wt x := by
  rw [wt_split,mem_graph.mp hx]
  exact tau_weight h _

theorem graph_dual (h : 4 ∣ k) (y : Word (k+k)) :
    y ∈ graph k ↔ ∀ x ∈ graph k, ∑ i, x i * y i = 0 := by
  constructor
  · intro hy x hx
    rw [dot_split,mem_graph.mp hx,mem_graph.mp hy,tau_adjoint,tau_involutive h,
      CharTwo.add_self_eq_zero]
  intro hy
  have hp (u : Word k) : (∑ i, u i * fst y i) = ∑ i, u i * tau (snd y) i := by
    have hu := hy (Fin.append u (tau u)) (by simp [mem_graph])
    rwa [dot_split,fst_append,snd_append,tau_adjoint,CharTwo.add_eq_zero] at hu
  have he : fst y = tau (snd y) := by
    funext i
    simpa [Pi.single_apply,ite_mul] using hp (Pi.single i 1)
  rw [mem_graph,he,tau_involutive h]

theorem graph_card (k : ℕ) : Nat.card (graph k) = 2^k := by
  let e : graph k ≃ Word k :=
    { toFun := fun x => fst x.val
      invFun := fun x => ⟨Fin.append x (tau x),by simp [mem_graph]⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only
        rw [← mem_graph.mp x.property,append_fst_snd])
      right_inv := fun x => fst_append x _ }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]

end Binary

/-- A doubly even self-dual binary code for every length divisible by eight. -/
def transvectionCode {k : ℕ} (h : 4 ∣ k) : TypeII k :=
  TypeII.ofLength (two_mul k).symm (Binary.graph k) (Binary.graph_even h) (Binary.graph_dual h)
    (Binary.graph_card k)

def hamming8 : TypeII 4 := transvectionCode (by decide)
def d16Code : TypeII 8 := transvectionCode (by decide)


namespace Binary
variable {m n : ℕ} (C : AddSubgroup (Word m)) (D : AddSubgroup (Word n))

def block : AddSubgroup (Word (m+n)) where
  carrier := {x | fst x ∈ C ∧ snd x ∈ D}
  zero_mem' := ⟨C.zero_mem,D.zero_mem⟩
  add_mem' hx hy := ⟨C.add_mem hx.1 hy.1,D.add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨C.neg_mem hx.1,D.neg_mem hx.2⟩

theorem mem_block {x : Word (m+n)} :
    x ∈ block C D ↔ fst x ∈ C ∧ snd x ∈ D := Iff.rfl

def blockEquiv : block C D ≃ C × D :=
    { toFun := fun x => (⟨fst x.val,x.property.1⟩,⟨snd x.val,x.property.2⟩)
      invFun := fun p => ⟨Fin.append p.1.val p.2.val,by simp [mem_block]⟩
      left_inv := fun x => Subtype.ext (append_fst_snd x.val)
      right_inv := fun p => Prod.ext (Subtype.ext (fst_append _ _)) (Subtype.ext (snd_append _ _)) }

theorem card_block : Nat.card (block C D) = Nat.card C * Nat.card D := by
  rw [Nat.card_congr (blockEquiv C D),Nat.card_prod]

end Binary
open Binary

/-- Orthogonal direct sum of two doubly even self-dual binary codes. -/
def TypeII.directSum {k l : ℕ} (C : TypeII k) (D : TypeII l) : TypeII (k+l) :=
  TypeII.ofLength (Nat.mul_add 2 k l).symm (block C.code D.code)
    (by
      intro x hx
      rw [wt_split]
      exact dvd_add (C.even _ hx.1) (D.even _ hx.2))
    (by
      intro y
      constructor
      · intro hy x hx
        rw [dot_split,(C.dual _).mp hy.1 _ hx.1,(D.dual _).mp hy.2 _ hx.2,zero_add]
      intro hy
      rw [mem_block,C.dual,D.dual]
      constructor
      · intro x hx
        have ht := hy (Fin.append x (0 : Word (2*l))) (by simp [mem_block,hx])
        simpa [dot_split] using ht
      · intro x hx
        have ht := hy (Fin.append (0 : Word (2*k)) x) (by simp [mem_block,hx])
        simpa [dot_split] using ht)
    (by rw [card_block,C.card,D.card,pow_add])

def hamming8Pair : TypeII 8 := hamming8.directSum hamming8

end RamifiedSiegelSeries.Elliptic

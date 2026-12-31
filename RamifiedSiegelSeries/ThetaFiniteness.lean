module

public import RamifiedSiegelSeries.ThetaGenerators

/-!
# Finiteness of the isometry classes in ranks 8 and 16

An ordered system of bounded generators determines a bounded integral
Gram matrix. Agreement of the matrices gives an isometry because all
pairings with the generators determine a lattice point.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open scoped Classical

variable {k B N : ℕ} {L D : EvenUnimodular k}

namespace Generators

variable (A : L.Generators B N) (C : D.Generators B N)

def gram (i j : Fin N) : Set.Icc (-(B:ℤ)) (B:ℤ) :=
  let m := (L.dual _).mp (A.vec j).property _ (A.vec i).property
  ⟨m.choose,by
    have h := pair_bound (A.bound i) (A.bound j)
    rw [m.choose_spec] at h
    show -(B:ℤ) ≤ m.choose ∧ m.choose ≤ B
    exact_mod_cast h⟩

theorem gram_eq (i j : Fin N) :
    ((A.gram i j).val:ℚ) = rationalPair (A.vec i).val (A.vec j).val :=
  ((L.dual _).mp (A.vec j).property _ (A.vec i).property).choose_spec.symm

def row (x : L.points) (i : Fin N) := rationalPair x.val (A.vec i).val

theorem row_add (x y : L.points) : A.row (x+y) = A.row x + A.row y :=
  funext fun i => pair_add_left x.val y.val (A.vec i).val

theorem row_inj : Function.Injective A.row := by
  intro x y h
  have h' := L.short_induction A.short
    (fun u => rationalPair x.val u.val = rationalPair y.val u.val)
    (by
      intro u hu
      obtain ⟨i,rfl⟩ := A.covers u hu
      exact congrFun h i)
    (by
      intro u v hu hv
      change rationalPair _ (u.val+v.val) = rationalPair _ (u.val+v.val)
      rw [pair_add_right,pair_add_right,hu,hv])
  exact L.pair_ext _ _ fun i => by rw [pair_comm _ x.val,pair_comm _ y.val]; exact h' _

theorem generator_rows (h : A.gram = C.gram) (i : Fin N) :
    A.row (A.vec i) = C.row (C.vec i) := by
  funext j
  rw [row,row,← gram_eq,← gram_eq,h]

theorem row_exists (h : A.gram = C.gram) (x : L.points) :
    ∃ y : D.points, A.row x = C.row y := by
  induction x using L.short_induction A.short with
  | small u hu =>
    obtain ⟨i,rfl⟩ := A.covers u hu
    exact ⟨C.vec i,A.generator_rows C h i⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by rw [row_add,row_add,hu,hv]⟩

theorem isometric_of_gram (h : A.gram = C.gram) : L.isometric D := by
  choose f hf using A.row_exists C h
  have hi : Function.Bijective f := by
    constructor
    · exact fun x y e => A.row_inj (by rw [hf,hf y,e])
    intro v
    obtain ⟨u,hu⟩ := C.row_exists A h.symm v
    exact ⟨u,C.row_inj ((hf u).symm.trans hu.symm)⟩
  have ha (x y) : f (x+y) = f x + f y := C.row_inj
    (by rw [← hf,row_add,row_add,hf x,hf y])
  refine ⟨Equiv.ofBijective _ hi,?_⟩
  intro x y
  change rationalPair (f x).val (f y).val = rationalPair x.val y.val
  induction y using L.short_induction A.short with
  | small u hu =>
    obtain ⟨i,rfl⟩ := A.covers u hu
    rw [show f (A.vec i) = C.vec i from C.row_inj
      ((hf _).symm.trans (A.generator_rows C h i))]
    exact congrFun (hf x).symm i
  | add u v hu hv =>
    rw [ha]
    change rationalPair _ ((f u).val+(f v).val) = rationalPair _ (u.val+v.val)
    rw [pair_add_right,pair_add_right,hu,hv]

end Generators

theorem finite_of_pairwise {ι : Type*} (F : ι → EvenUnimodular k)
    (hk : k = 4 ∨ k = 8) (h : ∀ i j, (F i).isometric (F j) → i = j) :
    Finite ι := by
  rcases isEmpty_or_nonempty ι with hι|hι
  · infer_instance
  obtain ⟨B,N,hg⟩ := (F (Classical.choice hι)).exists_generators hk
  let A := fun j => Classical.choice (hg (F j))
  exact Finite.of_injective (fun j => (A j).gram) fun a b he =>
    h a b ((A a).isometric_of_gram (A b) he)

end RamifiedSiegelSeries.Elliptic.EvenUnimodular

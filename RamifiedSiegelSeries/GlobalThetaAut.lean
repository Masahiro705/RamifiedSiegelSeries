module

public import RamifiedSiegelSeries.GlobalTheta

/-!
# Isometries of the Construction A lattice

An isometry is a bijection preserving the entire bilinear pairing.
The group is finite since the images of the coordinate frame determine
the map, and each image lies in a fixed finite box.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Finset
open scoped Classical UpperHalfPlane

variable {k : ℕ} (C : TypeII k)

/-- Twice the bilinear pairing, before dividing the lattice by √2. -/
def pairing (v w : CodeLattice C) : ℤ := ∑ i, v.val i * w.val i

def frame (i : Fin (2*k)) : CodeLattice C :=
  ⟨fun j => if i = j then 2 else 0, by
    convert C.code.zero_mem using 1
    funext j
    by_cases h : i = j <;> simp [h]
    simp [show (2 : ZMod 2) = 0 by decide]⟩

theorem pairing_frame (v : CodeLattice C) (i : Fin (2*k)) :
    pairing C (frame C i) v = 2*v.val i := by
  simp [pairing,frame,ite_mul]

theorem pairing_ext (v w : CodeLattice C)
    (h : ∀ i, pairing C (frame C i) v = pairing C (frame C i) w) : v = w := by
  exact Subtype.ext (funext fun i => by specialize h i; rw [pairing_frame,pairing_frame] at h; omega)

def latticeAut : Subgroup (Equiv.Perm (CodeLattice C)) where
  carrier := {g | ∀ u v, pairing C (g u) (g v) = pairing C u v}
  mul_mem' := by
    intro g h hg hh u v
    exact (hg _ _).trans (hh u v)
  one_mem' := fun _ _ => rfl
  inv_mem' := by
    intro g hg u v
    simpa using (hg (g.symm u) (g.symm v)).symm

theorem frame_bound (g : latticeAut C) (i j : Fin (2*k)) :
    (g.val (frame C i)).val j ∈ Set.Icc (-2 : ℤ) 2 := by
  let v := g.val (frame C i)
  have he : pairing C v v = 4 := by
    rw [show pairing C v v = _ from g.property (frame C i) (frame C i),pairing_frame]
    simp [frame]
  have hs : v.val j * v.val j ≤ pairing C v v :=
    single_le_sum (f := fun j => v.val j * v.val j) (fun a _ => mul_self_nonneg _) (mem_univ j)
  rw [he] at hs
  change -2 ≤ v.val j ∧ v.val j ≤ 2
  constructor <;> nlinarith

def frameImage (g : latticeAut C) (i j : Fin (2*k)) : Set.Icc (-2 : ℤ) 2 :=
  ⟨(g.val (frame C i)).val j,frame_bound C g i j⟩

theorem frameImage_injective : Function.Injective (frameImage C) := by
  intro f g h
  have he (i) : f.val (frame C i) = g.val (frame C i) :=
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun (congrFun h i) j))
  apply Subtype.ext
  apply Equiv.ext
  intro v
  obtain ⟨w,hw⟩ := g.val.surjective (f.val v)
  have hv : v = w := by
    apply pairing_ext C
    intro i
    exact (f.property (frame C i) v).symm.trans
      (by rw [he,← hw]; exact g.property _ _)
  rw [hv,hw,hv]

instance finite_latticeAut : Finite (latticeAut C) :=
  Finite.of_injective (frameImage C) (frameImage_injective C)

instance fintype_latticeAut : Fintype (latticeAut C) := Fintype.ofFinite _

def isometric (D : TypeII k) := ∃ g : CodeLattice C ≃ CodeLattice D,
  ∀ u v, pairing D (g u) (g v) = pairing C u v

theorem isometric_theta {D : TypeII k} (h : isometric C D) (z : ℍ) :
    codeTheta C z = codeTheta D z := by
  obtain ⟨g,hg⟩ := h
  rw [codeTheta_eq_tsum,codeTheta_eq_tsum,← g.tsum_eq (fun v => latticeTerm z v.val)]
  refine tsum_congr fun v => ?_
  have he := congrArg (fun t : ℤ => (t : ℂ)) (hg v v)
  simp only [pairing,Int.cast_sum,Int.cast_mul] at he
  simp only [latticeTerm,sq,he]

end RamifiedSiegelSeries.Elliptic

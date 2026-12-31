module

public import RamifiedSiegelSeries.GenusTransfer

/-!
# The full genus theta average in ranks eight and sixteen

We range over all additive subgroups of the fixed standard rational
space in the local genus, quotient by isometry, and give each class
weight the reciprocal of the order of its full isometry group.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open scoped Classical UpperHalfPlane

variable {k : ℕ} (L : EvenUnimodular k)

abbrev Genus := {D : AddSubgroup (RationalSpace k) // InGenus D L}

def member (D : L.Genus) := ofGenus D.val L D.property

def genusSetoid : Setoid L.Genus where
  r D E := (L.member D).isometric (L.member E)
  iseqv := by
    refine ⟨fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩,?_,?_⟩
    · rintro D E ⟨g,hg⟩
      exact ⟨g.symm,fun u v => by simpa using (hg (g.symm u) (g.symm v)).symm⟩
    rintro D E F ⟨g,hg⟩ ⟨f,hf⟩
    exact ⟨g.trans f, fun u v => (hf _ _).trans (hg u v)⟩

abbrev GenusClass := Quotient L.genusSetoid

instance : Nonempty L.GenusClass :=
  ⟨Quotient.mk _ ⟨L.points,L.inGenus_refl⟩⟩

def representative (q : L.GenusClass) : EvenUnimodular k := L.member q.out

theorem representative_mem (q : L.GenusClass) : InGenus (L.representative q).points L :=
  q.out.property

theorem representative_complete (D : AddSubgroup (RationalSpace k)) (h : InGenus D L) :
    ∃ q : L.GenusClass, (L.representative q).isometric (ofGenus D L h) := by
  let q : L.GenusClass := Quotient.mk _ ⟨D,h⟩
  exact ⟨q,Quotient.exact (Quotient.out_eq q)⟩

theorem representative_unique (q r : L.GenusClass)
    (h : (L.representative q).isometric (L.representative r)) : q = r := by
  have he : Quotient.mk L.genusSetoid q.out = Quotient.mk _ r.out := Quotient.sound h
  simpa using he

theorem finite_genus (hk : k = 4 ∨ k = 8) : Finite L.GenusClass :=
  finite_of_pairwise L.representative hk L.representative_unique

@[instance_reducible] def classFintype (hk : k = 4 ∨ k = 8) : Fintype L.GenusClass :=
  @Fintype.ofFinite _ (L.finite_genus hk)

def weight (q : L.GenusClass) : ℂ := autWeight (fun c => (L.representative c).aut) q

def mass (hk : k = 4 ∨ k = 8) : ℂ :=
  letI := L.classFintype hk
  ∑ q, L.weight q

theorem mass_ne (hk : k = 4 ∨ k = 8) : L.mass hk ≠ 0 := by
  let := L.classFintype hk
  exact mass_ne_zero (fun q => (L.representative q).aut)

def genusSeries (hk : k = 4 ∨ k = 8) (z : ℍ) : ℂ :=
  letI := L.classFintype hk
  (∑ q, L.weight q * ∑' v : (L.representative q).points, term z v.val) / L.mass hk

theorem genusSeries_eq_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    L.genusSeries hk z = ModularForm.E (by omega : 3 ≤ k) z := by
  let := L.classFintype hk
  exact average_aut L.representative hk z

theorem genusSeries_eq_theta (hk : k = 4 ∨ k = 8) (z : ℍ) :
    L.genusSeries hk z = L.theta z :=
  (L.genusSeries_eq_E hk z).trans (L.theta_eq_E hk z).symm

end RamifiedSiegelSeries.Elliptic.EvenUnimodular

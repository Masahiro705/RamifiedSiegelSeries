module

public import RamifiedSiegelSeries.GlobalThetaAut
public import RamifiedSiegelSeries.PadicEquation

/-!
# Genus averages in the Construction A family

We use the actual local spans and the doubled bilinear form. In each
genus we sum over isometry classes of the lattices admitting this
construction, with the reciprocal of the full isometry-group order.
No completeness of this family in a genus is assumed or asserted.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Finset
open scoped Classical UpperHalfPlane

variable {k : ℕ} (C : TypeII k)

instance : Finite (TypeII k) := by
  apply Finite.of_injective (fun D : TypeII k => (D.code : Set (Word (2*k))))
  rintro ⟨D,h₁,h₂,h₃⟩ ⟨E,t₁,t₂,t₃⟩ he
  cases (show D = E from SetLike.coe_injective he)
  rfl

def localSpan (R : Type*) [CommRing R] : Submodule R (Fin (2*k) → R) :=
  Submodule.span R (Set.range (fun v : CodeLattice C => fun i => (v.val i : R)))

theorem span_full (R : Type*) [CommRing R] (ht : IsUnit (2:R)) :
    localSpan C R = ⊤ := by
  obtain ⟨u,hu⟩ := ht
  apply top_unique
  intro v _
  have he (i) : (fun j => ((frame C i).val j : R)) ∈ localSpan C R :=
    Submodule.subset_span ⟨frame C i,rfl⟩
  have hs := Submodule.sum_mem (localSpan C R) (t := univ)
    (fun i _ => (localSpan C R).smul_mem (v i * ↑u⁻¹) (he i))
  convert hs using 1
  ext i
  simp [frame,mul_ite,← hu,mul_assoc]

def locallyIsometric (D : TypeII k) (R : Type*) [CommRing R] :=
  ∃ g : localSpan C R ≃ₗ[R] localSpan D R, ∀ u v,
    (∑ i, (g u).val i * (g v).val i) = ∑ i, u.val i * v.val i

theorem local_refl (R : Type*) [CommRing R] : locallyIsometric C C R :=
  ⟨LinearEquiv.refl R _,fun _ _ => rfl⟩

theorem local_full (D : TypeII k) (R : Type*) [CommRing R] (ht : IsUnit (2:R)) :
    locallyIsometric C D R := by
  unfold locallyIsometric
  rw [span_full C R ht,span_full D R ht]
  exact ⟨LinearEquiv.refl R _,fun _ _ => rfl⟩

def sameGenus (D : TypeII k) :=
  locallyIsometric C D ℝ ∧ ∀ (p : ℕ) [Fact p.Prime], locallyIsometric C D ℤ_[p]

theorem sameGenus_iff (D : TypeII k) :
    sameGenus C D ↔ locallyIsometric C D ℤ_[2] := by
  refine ⟨fun h => h.2 2, fun h => ⟨local_full C D ℝ (by norm_num),?_⟩⟩
  intro p inst
  by_cases hp : p = 2
  · subst p
    exact h
  exact local_full C D _ (Local.PadicModel.two_unit p hp)

abbrev GenusModel := {D : TypeII k // sameGenus C D}

instance : Nonempty (GenusModel C) :=
  ⟨C,⟨local_refl C _,fun _ _ => local_refl C _⟩⟩

def isoSetoid : Setoid (GenusModel C) where
  r D E := isometric D.val E.val
  iseqv := by
    refine ⟨fun D => ⟨Equiv.refl _,fun _ _ => rfl⟩,?_,?_⟩
    · rintro D E ⟨g,hg⟩
      exact ⟨g.symm,fun u v => by simpa using (hg (g.symm u) (g.symm v)).symm⟩
    rintro D E F ⟨g,hg⟩ ⟨f,hf⟩
    exact ⟨g.trans f, fun u v => (hf _ _).trans (hg u v)⟩

abbrev GenusClass := Quotient (isoSetoid C)

instance : Nonempty (GenusClass C) :=
  ⟨Quotient.mk _ ⟨C,⟨local_refl C _,fun _ _ => local_refl C _⟩⟩⟩

instance : Fintype (GenusClass C) := Fintype.ofFinite _

def representative (q : GenusClass C) := q.out.val

theorem representative_mem (q : GenusClass C) : sameGenus C (representative C q) :=
  q.out.property

theorem representative_complete (D : TypeII k) (h : sameGenus C D) :
    ∃ q : GenusClass C, isometric (representative C q) D := by
  let q : GenusClass C := Quotient.mk _ ⟨D,h⟩
  exact ⟨q,Quotient.exact (Quotient.out_eq q)⟩

theorem representative_unique (q r : GenusClass C)
    (h : isometric (representative C q) (representative C r)) : q = r := by
  have he : Quotient.mk (isoSetoid C) q.out = Quotient.mk _ r.out := Quotient.sound h
  simpa using he

def genusSeries := genusTheta (autWeight fun q => latticeAut (representative C q))
  (fun q z => ∑' v : CodeLattice (representative C q), latticeTerm z v.val)

theorem genusSeries_eq_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    genusSeries C z = ModularForm.E (by omega : 3 ≤ k) z := by
  exact genusTheta_eq_of_eq _ (mass_ne_zero (fun q => latticeAut (representative C q)))
    _ _ (fun q w => (latticeTheta_eq_E (representative C q) hk w).tsum_eq) z

end RamifiedSiegelSeries.Elliptic

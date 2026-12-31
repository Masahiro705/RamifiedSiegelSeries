module

public import RamifiedSiegelSeries.WeylExpansion

/-! # The basis of the space of ramified sections on the symplectic group -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ}

/-- Restrict to the group, forgetting choices of extension to singular matrices. -/
def sectionSpace (hχ : TameQuadratic π χ) (n : ℕ) :
    Submodule ℂ (symplecticGroup (Fin n) F → ℂ) where
  carrier := {f | ∃ Φ : Block n F → ℂ, RamifiedSection π 1 χ Φ ∧
    (fun G : symplecticGroup (Fin n) F => Φ G.val) = f}
  zero_mem' := by
    refine ⟨0,⟨fun t ht => hχ.2.1 _ (by simpa using ht),?_,?_⟩,rfl⟩ <;> intros <;> simp
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨f+g,⟨hf.1,?_,?_⟩,rfl⟩
    · intro A B D hp x
      simp only [Pi.add_apply, hf.2.1 _ _ _ hp, hg.2.1 _ _ _ hp, mul_add]
    · intro a b c d hk hd x
      simp only [Pi.add_apply, hf.2.2 _ _ _ _ hk hd, hg.2.2 _ _ _ _ hk hd, mul_add]
  smul_mem' := by
    rintro α _ ⟨f,hf,rfl⟩
    refine ⟨α • f,⟨hf.1,?_,?_⟩,rfl⟩
    · intro A B D hp x
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.1 _ _ _ hp, mul_left_comm α]
    · intro a b c d hk hd x
      simp only [Pi.smul_apply, smul_eq_mul, hf.2.2 _ _ _ _ hk hd, mul_left_comm α]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

theorem standardSection_tame (hp : Irreducible π) (hχ : TameQuadratic π χ)
    (t : Fin (n+1)) : StandardSection π χ t (standardSection π χ t) := by
  refine standardSection_standard hp.not_isUnit ⟨hχ.1,?_⟩ hχ.2.1 hχ.2.2.1 _
  intro a ha
  rcases sq_eq_one_iff.mp (hχ.2.2.1 a ha) with he | he <;> simp [he]

def weylVector (hp : Irreducible π) (hχ : TameQuadratic π χ)
    (t : Fin (n+1)) : sectionSpace hχ n :=
  ⟨fun G => standardSection π χ t G.val, _, (standardSection_tame hp hχ t).1, rfl⟩

theorem weylVector_independent (hp : Irreducible π) (hχ : TameQuadratic π χ) (n : ℕ) :
    LinearIndependent ℂ (fun t : Fin (n+1) => weylVector hp hχ t) :=
  LinearIndependent.of_comp (sectionSpace hχ n).subtype
    (weyl_linearIndependent hp (standardSection_tame hp hχ))

def weylPoint (O F : Type*) [CommRing O] [Field F] [Algebra O F]
    (j : Fin (n+1)) : symplecticGroup (Fin n) F :=
  ⟨(weyl O j).map (algebraMap O F), SymplecticGroup.map_mem (weyl_symplectic O j) _⟩

theorem weylVector_point (hp : Irreducible π) (hχ : TameQuadratic π χ) (i j : Fin (n+1)) :
    (weylVector hp hχ i).val (weylPoint O F j) = if j=i then 1 else 0 :=
  (standardSection_tame hp hχ i).weyl_apply hp j

theorem sum_weylVector (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (f : sectionSpace hχ n) :
    ∑ i, f.val (weylPoint O F i) • weylVector hp hχ i = f := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  obtain ⟨Φ,hΦ,he⟩ := f.property
  rw [← he]
  funext G
  rw [Finset.sum_apply]
  exact (weyl_expansion hp ht hχ hΦ (standardSection_tame hp hχ) G.property).symm

def weylBasis (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (n : ℕ) :
    Module.Basis (Fin (n+1)) ℂ (sectionSpace hχ n) :=
  Module.Basis.mk (weylVector_independent hp hχ n) (by
    intro f _
    rw [← sum_weylVector hp ht hχ f]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩))

@[simp] theorem weylBasis_apply (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (i : Fin (n+1)) :
    weylBasis hp ht hχ n i = weylVector hp hχ i := Module.Basis.mk_apply _ _ _

@[simp] theorem weylBasis_repr (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (f : sectionSpace hχ n) (j : Fin (n+1)) :
    (weylBasis hp ht hχ n).repr f j = f.val (weylPoint O F j) := by
  have he := congrArg (fun v : sectionSpace hχ n => v.val (weylPoint O F j))
    ((weylBasis hp ht hχ n).sum_repr f)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, weylBasis_apply, weylVector_point, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
  exact he

theorem sectionSpace_finrank (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (n : ℕ) :
    Module.finrank ℂ (sectionSpace hχ n) = n+1 := by
  rw [Module.finrank_eq_card_basis (weylBasis hp ht hχ n), Fintype.card_fin]

end RamifiedSiegelSeries.Local

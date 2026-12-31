module

public import RamifiedSiegelSeries.GlobalHeckeAction
public import RamifiedSiegelSeries.GlobalHeckeCusp

/-!
# U(p) on all arguments of the local standard sections

The operator constructed from the integral double coset preserves the
level-one induced representation. Evaluation at the Weyl representatives
therefore determines its action on the entire symplectic group.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n p : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

theorem section_expansion (hp : Irreducible π) (ht : IsUnit (2:O))
    (hf : RamifiedSection π 1 χ f)
    (hs : ∀ t : Fin (n+1), StandardSection π χ t (standardSection π χ t))
    {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) :
    f g = ∑ t : Fin (n+1), f (weyl F t) * standardSection π χ t g := by
  obtain ⟨t,hg',_⟩ := weyl_cover hp ht hg
  rw [Finset.sum_eq_single t]
  · obtain ⟨P,Q,D,a,b,c,d,hP,hk,hc,_,rfl⟩ := hg'
    have hc' : ∀ i j, π^1 ∣ c i j := fun i j => by simpa using hc i j
    rw [hf.2.2 _ _ _ _ hk hc',hf.2.1 _ _ _ hP,(hs t).1.2.2 _ _ _ _ hk hc',
      (hs t).1.2.1 _ _ _ hP,(hs t).2.1,weyl_map]
    ring
  · intro i _ hi
    have he : standardSection π χ i g = 0 := by
      by_contra h
      exact hi (((hs i).2.2 _ h).index_unique hp hg')
    rw [he,mul_zero]
  · simp

variable [Fact p.Prime] (e : ZMod p ≃+* Level π 1)
    (hπ : (p:O) = π) (hp : Irreducible π) (ht : IsUnit (2:O))

include e hπ hp ht

theorem induced_expansion (hm : UnitParameter O χ)
    (hs : ∀ t : Fin (n+1), StandardSection π χ t (standardSection π χ t))
    (i : Fin (n+1)) {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) :
    induced p (standardSection π χ i) g =
      ∑ t : Fin (n+1), cuspSum p π χ i t * standardSection π χ t g :=
  section_expansion hp ht (induced_section e hπ hp hm (hs i).1) hs hg

/-- Quadratic character, in the normalization with the common scalar removed. -/
theorem induced_quadratic (hχ : TameQuadratic π χ)
    (i : Fin (n+1)) {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) :
    induced p (standardSection π χ i) g =
      ∑ t : Fin (n+1), Gunji.M p (χ (algebraMap O F π)) (χ (-1)) n i t *
        standardSection π χ t g := by
  rw [induced_expansion e hπ hp ht hχ.unitParameter (standardSection_tame hp hχ) i hg]
  simp only [cuspSum_quadratic e hπ hp ht hχ,Gunji.M_apply]

/-- Trivial character, with the same geometric correspondence and normalization. -/
theorem induced_trivial [∀ r, Fintype (Level π r)] (s : ℂ)
    (i : Fin (n+1)) {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) :
    let χ := centered π (1 : F → ℂ) n s
    induced p (standardSection π χ i) g =
      ∑ t : Fin (n+1), Gunji.Trivial.entry p (χ (algebraMap O F π)) i.val t.val *
        standardSection π χ t g := by
  intro χ
  rw [induced_expansion e hπ hp ht (Trivial.unitParameter F hp n s)
    (Trivial.standard F hp s) i hg]
  exact Finset.sum_congr rfl fun t _ => congrArg (· * standardSection π χ t g)
    (cuspSum_trivial e hπ hp ht F s i t)

end RamifiedSiegelSeries.GlobalHecke

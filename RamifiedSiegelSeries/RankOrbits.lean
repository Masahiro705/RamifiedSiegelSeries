module

public import RamifiedSiegelSeries.ColumnChange
public import RamifiedSiegelSeries.WittExtension

/-! # Orbits on the zero Gram set and the exact space of rank functions -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset AtInfinity Local
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {m n j : ℕ} [Fintype V] [Fintype K]
    {u v : Fin n → V} {ψ : AddChar K ℂ}

omit [Fintype K] in
/-- Every nonempty stratum is one orbit, including the zero stratum. -/
theorem stratum_related (h : SplitOdd B m) (hu : u ∈ stratum B n j) (hv : v ∈ stratum B n j) :
    Related B u v := by
  obtain ⟨hU,hx⟩ := mem_stratum.mp hu
  obtain ⟨hV,hy⟩ := mem_stratum.mp hv
  let X := columns K u
  let Y := columns K v
  let e : X ≃ₗ[K] Y := LinearEquiv.ofFinrankEq _ _ (hU.trans hV.symm)
  let f := Y.subtype ∘ₗ e.toLinearMap
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have he (x y : X) : B (f x) (f y) = B x y :=
    (hy _ (e x).property _ (e y).property).trans (hx _ x.property _ y.property).symm
  obtain ⟨g,hg,hf⟩ := witt_extension h f hi he
  have hr : (g.toLinearMap ∘ₗ columnMap K u).range = (columnMap K v).range := by
    rw [LinearMap.range_comp,columnMap_range,columnMap_range]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change g x ∈ Y
      exact (hf ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨_,x.property,(hf x).trans (congrArg Subtype.val hx)⟩
  obtain ⟨a,ha⟩ := same_range_change _ _ hr
  exact ⟨g,a,hg,ha⟩

/-- The rank lift identifies all unipotent-fixed functions invariant under
the ordinary orthogonal and right GL actions, with unique coordinates. -/
theorem rankLift_iff (h : SplitOdd B m) (hψ : ψ ≠ 0) (f : (Fin n → V) → ℂ) :
    (∃! c : CVec (min m n), rankLift B m n c = f) ↔
      (∀ S : Sym n K, unipotent B ψ S f = f) ∧
      ∀ u v, Related B u v → f u = f v := by
  rw [unipotent_fixed_iff h.symm h.odd hψ]
  constructor
  · rintro ⟨c,rfl,_⟩
    constructor
    · intro u hu
      exact sum_eq_zero fun i _ => ite_eq_right fun hi => hu (mem_stratum.mp hi).2
    intro u v hv
    unfold rankLift
    simp_rw [hv.stratum]
  rintro ⟨hs,hr⟩
  have hrep (i : Fin (min m n+1)) : ∃ w, w ∈ stratum B n i.val := by
    have hp := rankWeight_pos h n i
    unfold rankWeight at hp
    exact card_pos.mp (show 0 < (stratum B n i.val).card by exact_mod_cast hp)
  choose w hw using hrep
  let c := fun i => f (w i)
  have hc : rankLift B m n c = f := by
    funext u
    by_cases hu : Isotropic B (columns K u)
    · let j : Fin (min m n+1) := ⟨finrank K (columns K u),Nat.lt_succ_of_le
        (le_min (isotropic_bound h hu) (columns_bound u))⟩
      have hj : u ∈ stratum B n j.val := mem_stratum.mpr ⟨rfl,hu⟩
      rw [rankLift_eq c hj]
      exact hr _ _ (stratum_related h (hw j) hj)
    rw [hs u hu]
    exact sum_eq_zero fun i _ => ite_eq_right fun hi => hu (mem_stratum.mp hi).2
  exact ⟨c,hc,fun _ hc' => rankLift_injective h n (hc'.trans hc.symm)⟩

end RamifiedSiegelSeries.FiniteFourier

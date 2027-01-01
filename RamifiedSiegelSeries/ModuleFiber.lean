module
public import RamifiedSiegelSeries.ModuleSpecialization

/-! # Abstract fiber versus the image under specialization -/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule.Explicit
open Polynomial Module

variable (M : Type*) [AddCommGroup M] [Module ParamRing M] [Module ℂ M]
  [IsScalarTower ℂ ParamRing M]

/-- The dimension of M/(T-x)M. -/
def fiberDimension (x : ℂ) : ℕ :=
  finrank ℂ (M ⧸ LinearMap.range ((LinearMap.lsmul ParamRing M (X-C x)).restrictScalars ℂ))

theorem fiber_of_basis {n : ℕ} (B : Basis (Idx n) ParamRing M) (x : ℂ) :
    fiberDimension M x = n+1 := by
  let E := B.equivFun
  let L : M →ₗ[ℂ] (Idx n → ℂ) :=
    LinearMap.pi fun i => (leval x).comp
      ((LinearMap.proj i).comp (E.restrictScalars ℂ).toLinearMap)
  have hs : Function.Surjective L := by
    intro y
    refine ⟨E.symm (fun i => C (y i)),funext fun i => ?_⟩
    change (E (E.symm _) i).eval x = _
    rw [E.apply_symm_apply,eval_C]
  have hk : LinearMap.range ((LinearMap.lsmul ParamRing M (X-C x)).restrictScalars ℂ) =
      LinearMap.ker L := by
    ext y
    rw [LinearMap.mem_range,LinearMap.mem_ker,funext_iff]
    change (∃ w : M, (X-C x) • w = y) ↔ ∀ i, (E y i).eval x = 0
    constructor
    · rintro ⟨w,rfl⟩ i
      rw [map_smul,Pi.smul_apply,smul_eq_mul,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
    · intro h
      choose c hc using fun i => dvd_iff_isRoot.mpr (show IsRoot (E y i) x from h i)
      refine ⟨E.symm c,E.injective ?_⟩
      rw [map_smul,E.apply_symm_apply]
      exact funext fun i => (hc i).symm
  unfold fiberDimension
  exact ((Submodule.quotEquivOfEq _ _ hk).trans (L.quotKerEquivOfSurjective hs)).finrank_eq.trans
    ((finrank_pi ℂ).trans (Fintype.card_fin _))

end RamifiedSiegelSeries.Local.SiegelModule.Explicit

namespace RamifiedSiegelSeries.Local.SiegelModule.Datum
open Explicit Polynomial Module
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F)

/-- The abstract fiber has full dimension even when evaluation loses rank. -/
theorem abstract_fiber (n : ℕ) (x : ℂ) :
    fiberDimension (D.seriesModule n) x = n+1 :=
  fiber_of_basis _ (D.explicitBasis n) x

end RamifiedSiegelSeries.Local.SiegelModule.Datum

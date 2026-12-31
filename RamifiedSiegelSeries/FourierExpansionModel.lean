module

public import RamifiedSiegelSeries.FiniteFourierCounts

/-!
# Standard odd orthogonal space of §10.1

Coordinates are (x,z,y), retaining the same index on paired coordinates
xᵢ,yᵢ. The polar form includes the factor 2 used in the Fourier character.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module

abbrev Standard (K : Type*) (m : ℕ) := (Fin m → K) × K × (Fin m → K)

variable {K : Type*} [Field K] {m : ℕ}

def standardQ (v : Standard K m) : K :=
  2 * (v.1 ⬝ᵥ v.2.2) + v.2.1 ^ 2

def standardB (K : Type*) [Field K] (m : ℕ) :
    Standard K m →ₗ[K] Standard K m →ₗ[K] K where
  toFun v :=
    { toFun := fun w ↦ 2 * (v.1 ⬝ᵥ w.2.2 + w.1 ⬝ᵥ v.2.2 + v.2.1 * w.2.1)
      map_add' := by
        intro w x
        simp [dotProduct_add, add_dotProduct]
        ring
      map_smul' := by
        intro a w
        simp [smul_dotProduct, dotProduct_smul]
        ring }
  map_add' := by
    intro v x
    apply LinearMap.ext
    intro w
    simp [dotProduct_add, add_dotProduct]
    ring
  map_smul' := by
    intro a v
    apply LinearMap.ext
    intro w
    simp [smul_dotProduct, dotProduct_smul]
    ring

theorem standardB_apply (v w : Standard K m) :
    standardB K m v w = 2 * (v.1 ⬝ᵥ w.2.2 + w.1 ⬝ᵥ v.2.2 + v.2.1 * w.2.1) := rfl

theorem standard_polar (v w : Standard K m) :
    standardQ (v+w) - standardQ v - standardQ w = standardB K m v w := by
  simp [standardQ, standardB_apply, dotProduct_add, add_dotProduct]
  ring

theorem standard_diagonal (v : Standard K m) : standardB K m v v = 2 * standardQ v := by
  rw [standardB_apply, standardQ]
  ring

private theorem standard_inj (h2 : (2:K) ≠ 0) :
    Function.Injective (standardB K m).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have he (w : Standard K m) : standardB K m w v = 0 := DFunLike.congr_fun hv w
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ (funext fun i ↦ ?_))
  · simpa [standardB_apply, h2] using he (0, 0, Pi.single i 1)
  · simpa [standardB_apply, h2] using he (0, 1, 0)
  · simpa [standardB_apply, h2] using he (Pi.single i 1, 0, 0)

/-- The standard coordinates supply all the axioms of the finite Fourier model,
over any field of characteristic different from two. -/
theorem standard_split (h2 : (2:K) ≠ 0) (m : ℕ) : SplitOdd (standardB K m) m := by
  refine ⟨h2, ?_, ?_, ?_, ?_⟩
  · intro v w
    rw [standardB_apply, standardB_apply]
    ring
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp (standard_inj h2)
  · simp [Standard, finrank_prod]
    omega
  · refine ⟨(LinearMap.inl K (Fin m → K) (K × (Fin m → K))).range, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, finrank_pi, Fintype.card_fin]
    · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
      simp [standardB_apply]

theorem standard_isotropic (h2 : (2:K) ≠ 0) (X : Submodule K (Standard K m)) :
    Isotropic (standardB K m) X ↔ ∀ v ∈ X, standardQ v = 0 := by
  constructor
  · intro h v hv
    exact (mul_eq_zero.mp ((standard_diagonal v).symm.trans (h v hv v hv))).resolve_left h2
  · intro h v hv w hw
    rw [← standard_polar, h v hv, h w hw, h (v+w) (X.add_mem hv hw), sub_zero, sub_zero]

end RamifiedSiegelSeries.FiniteFourier

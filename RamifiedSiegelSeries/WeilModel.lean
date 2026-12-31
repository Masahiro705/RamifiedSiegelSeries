module

public import RamifiedSiegelSeries.FullSymplectic

/-!
# Transport to any irreducible Heisenberg model

Every isomorphism from the Schrödinger model induces the same Weil action
on the target. The characterization quantifies over all intertwining
isomorphisms, so it does not retain a preferred basis or vacuum vector.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    {π : Heis B n →* Module.End ℂ E}

local notation "L" => ((Fin n → V) → ℂ)

/-- An identification with the Schrödinger model as a Heisenberg module. -/
def IsModel (ψ : AddChar K ℂ) (π : Heis B n →* Module.End ℂ E) (T : L ≃ₗ[ℂ] E) : Prop :=
  ∀ a f, T (schrodinger ψ a f) = π a (T f)

theorem IsModel.scalar (hp : Function.Surjective B.flip) (hψ : ψ ≠ 0)
    {T S : L ≃ₗ[ℂ] E} (ht : IsModel ψ π T) (hu : IsModel ψ π S) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f, S f = c • T f := by
  obtain ⟨c,hc⟩ := schrodinger_commutant hp hψ (T.symm.toLinearMap.comp S.toLinearMap) (by
    intro a f
    change T.symm (S (schrodinger ψ a f)) = schrodinger ψ a (T.symm (S f))
    apply T.injective
    rw [T.apply_symm_apply,hu,ht,T.apply_symm_apply])
  have h (f : L) : S f = c • T f := by
    have he : T.symm (S f) = c • f := hc f
    rw [← T.apply_symm_apply (S f), he, map_smul]
  refine ⟨c,fun he => ?_,h⟩
  exact one_ne_zero (show (1 : L) = 0 from S.injective (by rw [h,he,zero_smul,map_zero]))

variable [Nontrivial E] (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (π : Heis B n →* Module.End ℂ E)
    (hc : ∀ (z : K) (v : E), π ⟨0,0,z⟩ v = ψ z • v)
    (hirr : ∀ S : Submodule ℂ E, (∀ a, ∀ v ∈ S, π a v ∈ S) → S ≠ ⊥ → S = ⊤)

include hs hp h2 hψ hc hirr in
theorem stone_von_neumann_dimension :
    FiniteDimensional ℂ E ∧ finrank ℂ E = Fintype.card V ^ n := by
  obtain ⟨T,_⟩ := stone_von_neumann hs hp h2 hψ π hc hirr
  exact ⟨T.finiteDimensional, by rw [← T.finrank_eq,finrank_pi,Fintype.card_fun,Fintype.card_fin]⟩

include hc hirr in
/-- The unique full action transported by every Heisenberg identification,
together with covariance in the target representation. -/
theorem stone_von_neumann_weil :
    ∃! R : fullSp B n →* (E ≃ₗ[ℂ] E),
      (∀ (T : L ≃ₗ[ℂ] E), IsModel ψ π T →
        ∀ g f, R g (T f) = T (fullWeil hs hp h2 hψ n g f)) ∧
      (∀ g a v, R g (π a v) = π (fullSpAction B n g a) (R g v)) := by
  obtain ⟨T,ht⟩ := stone_von_neumann hs hp h2 hψ π hc hirr
  let W := fullWeil hs hp h2 hψ n
  let R : fullSp B n →* (E ≃ₗ[ℂ] E) :=
    { toFun := fun g => (T.symm.trans (W g)).trans T
      map_one' := by
        apply LinearEquiv.ext
        intro v
        simp
      map_mul' := by
        intro g h
        apply LinearEquiv.ext
        intro v
        simp [mul_apply_eq_comp] }
  have he (g) (f : L) : R g (T f) = T (W g f) := by
    change T (W g (T.symm (T f))) = _
    rw [T.symm_apply_apply]
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · intro S hS g f
    obtain ⟨c,_,h⟩ := IsModel.scalar hp hψ (show IsModel ψ π T from ht) hS
    rw [h,h,map_smul,he]
  · intro g a v
    obtain ⟨f,rfl⟩ := T.surjective v
    rw [← ht,he,he,← ht]
    exact congrArg T ((fullWeil_spec hs hp h2 hψ g).covariance a f)
  · rintro R' ⟨h,_⟩
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    obtain ⟨f,rfl⟩ := T.surjective v
    exact (h T ht g f).trans (he g f).symm

end RamifiedSiegelSeries.FiniteFourier

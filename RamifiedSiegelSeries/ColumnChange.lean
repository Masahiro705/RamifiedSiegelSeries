module

public import RamifiedSiegelSeries.FiniteFourierProjector

/-!
# Right change of variables on the space of tuples

A tuple represents the map sending standard basis vectors to its entries.
For two maps with the same range choose a splitting over that range. A
change of coordinates on the kernel yields a change on the entire source.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset AtInfinity
open scoped Classical

variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] {n m : ℕ} {B : V →ₗ[K] V →ₗ[K] K}

private theorem split_over_range (f : E →ₗ[K] V) :
    ∃ e : E ≃ₗ[K] (f.range × f.ker), ∀ x, ((e x).1 : V) = f x := by
  obtain ⟨S,hS⟩ := f.ker.exists_isCompl
  exact ⟨LinearMap.equivProdOfSurjectiveOfIsCompl f.rangeRestrict (f.ker.projectionOnto S hS)
    f.range_rangeRestrict (Submodule.range_projectionOnto hS)
    (by rw [LinearMap.ker_rangeRestrict,Submodule.ker_projectionOnto]; exact hS),fun _ => rfl⟩

theorem same_range_change [FiniteDimensional K E] (f g : E →ₗ[K] V)
    (hr : f.range = g.range) : ∃ a : E ≃ₗ[K] E, g = f ∘ₗ a.toLinearMap := by
  obtain ⟨e,he⟩ := split_over_range f
  obtain ⟨d,hd⟩ := split_over_range g
  have hk : finrank K g.ker = finrank K f.ker := by
    have H := f.finrank_range_add_finrank_ker
    rw [hr] at H
    exact Nat.add_left_cancel (g.finrank_range_add_finrank_ker.trans H.symm)
  let w := (LinearEquiv.ofEq _ _ hr.symm).prodCongr (LinearEquiv.ofFinrankEq _ _ hk)
  let a := d.trans (w.trans e.symm)
  refine ⟨a,LinearMap.ext fun x => ?_⟩
  change g x = f (e.symm (w (d x)))
  rw [← he,e.apply_symm_apply]
  exact (hd x).symm

def columnMap (K : Type*) [Field K] [Module K V] (u : Fin n → V) :
    (Fin n → K) →ₗ[K] V := (Pi.basisFun K (Fin n)).constr K u

theorem columnMap_range (u : Fin n → V) : (columnMap K u).range = columns K u :=
  Basis.constr_range _ _

/-- The ordinary orthogonal action and right GL change of variables. -/
def Related (B : V →ₗ[K] V →ₗ[K] K) (u v : Fin n → V) : Prop :=
  ∃ (g : V ≃ₗ[K] V) (a : (Fin n → K) ≃ₗ[K] (Fin n → K)),
    (∀ x y, B (g x) (g y) = B x y) ∧
    columnMap K v = (g.toLinearMap ∘ₗ columnMap K u) ∘ₗ a.toLinearMap

variable [Fintype V]

theorem Related.stratum {u v : Fin n → V} (hr : Related B u v) (j : ℕ) :
    u ∈ stratum B n j ↔ v ∈ stratum B n j := by
  obtain ⟨g,a,hg,h⟩ := hr
  have he : (columns K u).map g.toLinearMap = columns K v := by
    rw [← columnMap_range,← columnMap_range,h,
      LinearMap.range_comp_of_range_eq_top _ a.range,LinearMap.range_comp]
  let e := g.ofSubmodules _ _ he
  rw [mem_stratum, mem_stratum,e.finrank_eq]
  refine and_congr_right fun _ => ⟨fun hu x hx y hy => ?_,fun hv x hx y hy => ?_⟩
  · rw [← he] at hx hy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact (hg x y).trans (hu x hx y hy)
  · rw [← hg]
    apply hv
    · rw [← he]; exact ⟨_,hx,rfl⟩
    · rw [← he]; exact ⟨_,hy,rfl⟩

end RamifiedSiegelSeries.FiniteFourier

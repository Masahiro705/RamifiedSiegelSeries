module

public import RamifiedSiegelSeries.WittPairs
public import RamifiedSiegelSeries.WittExtension

/-! # Orthogonal orbits of ordered pairs of totally isotropic subspaces -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {m : ℕ} {X Y X' Y' : Submodule K V}

/-- Extend the partial isometry on the sum to a single ambient isometry. -/
theorem pair_orbit (h : SplitOdd B m) (hx : Isotropic B X) (hy : Isotropic B Y)
    (hx' : Isotropic B X') (hy' : Isotropic B Y')
    (hi : finrank K X = finrank K X') (hj : finrank K Y = finrank K Y')
    (hk : pairingRank B X Y = pairingRank B X' Y')
    (ht : finrank K (X ⊓ Y : Submodule K V) = finrank K (X' ⊓ Y' : Submodule K V)) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧
      X.map g.toLinearMap = X' ∧ Y.map g.toLinearMap = Y' := by
  obtain ⟨f,hf,hb,hx₁,hy₁⟩ := pair_partial_isometry h hx hy hx' hy' hi hj hk ht
  obtain ⟨g,hg,he⟩ := witt_extension h f hf hb
  refine ⟨g,hg,Submodule.eq_of_le_of_finrank_eq ?_ ((g.finrank_map_eq X).trans hi),
    Submodule.eq_of_le_of_finrank_eq ?_ ((g.finrank_map_eq Y).trans hj)⟩
  · rintro _ ⟨x,hx,rfl⟩
    have he' : g x = _ := he ⟨x,(show X ≤ X ⊔ Y from le_sup_left) hx⟩
    exact he'.symm ▸ hx₁ ⟨x,hx⟩
  · rintro _ ⟨y,hy,rfl⟩
    have he' : g y = _ := he ⟨y,(show Y ≤ X ⊔ Y from le_sup_right) hy⟩
    exact he'.symm ▸ hy₁ ⟨y,hy⟩

theorem pairingRank_map_eq (g : V ≃ₗ[K] V) (hg : ∀ x y, B (g x) (g y) = B x y)
    (X Y : Submodule K V) :
    pairingRank B (X.map g.toLinearMap) (Y.map g.toLinearMap) = pairingRank B X Y := by
  have he : (Y ⊓ (pairMap B X).ker).map g.toLinearMap =
      Y.map g.toLinearMap ⊓ (pairMap B (X.map g.toLinearMap)).ker := by
    ext v
    constructor
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      refine ⟨⟨y,hy,rfl⟩, mem_perp.mpr ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (hg _ _).trans (mem_perp.mp h x hx)
    · rintro ⟨⟨y,hy,rfl⟩,h⟩
      exact ⟨y,⟨hy,mem_perp.mpr fun x hx ↦ (hg x y).symm.trans
        (mem_perp.mp h _ ⟨x,hx,rfl⟩)⟩,rfl⟩
  have h₁ := restricted_rank (pairMap B (X.map g.toLinearMap)) (Y.map g.toLinearMap)
  rw [← he,g.finrank_map_eq,g.finrank_map_eq] at h₁
  exact Nat.add_right_cancel (h₁.trans (restricted_rank (pairMap B X) Y).symm)

/-- Proposition 11.1. The two dimensions, pairing rank and intersection
dimension classify ordered pairs up to a common orthogonal transformation. -/
theorem pair_orbit_iff (h : SplitOdd B m) (hx : Isotropic B X) (hy : Isotropic B Y)
    (hx' : Isotropic B X') (hy' : Isotropic B Y') :
    (∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧
      X.map g.toLinearMap = X' ∧ Y.map g.toLinearMap = Y') ↔
    finrank K X = finrank K X' ∧ finrank K Y = finrank K Y' ∧
    pairingRank B X Y = pairingRank B X' Y' ∧
    finrank K (X ⊓ Y : Submodule K V) = finrank K (X' ⊓ Y' : Submodule K V) := by
  constructor
  · rintro ⟨g,hg,rfl,rfl⟩
    exact ⟨(g.finrank_map_eq _).symm,(g.finrank_map_eq _).symm,
      (pairingRank_map_eq g hg X Y).symm, by
        rw [← Submodule.map_inf g.toLinearMap g.injective, g.finrank_map_eq]⟩
  · rintro ⟨hi,hj,hk,ht⟩
    exact pair_orbit h hx hy hx' hy' hi hj hk ht

end RamifiedSiegelSeries.FiniteFourier

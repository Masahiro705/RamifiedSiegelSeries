module

public import RamifiedSiegelSeries.WeylBasis

/-! # Support and disjointness of the Weyl cells

Distinct cells are disjoint, without hypotheses on two or on the
existence of characters. For the tamely ramified setting, evaluation
of the simultaneous open-cell coordinates also proves coverage.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {i j : Fin (n+1)} {G : Block n F} {f : Block n F → ℂ}

theorem InStandardCell.transports (h : InStandardCell π i G) (χ : F → ℂ) :
    ∃ z, Transports π χ G ((weyl O i).map (algebraMap O F)) z := by
  obtain ⟨P,Q,D,a,b,c,d,hp,hk,hc,_,he⟩ := h
  exact ⟨_,P,Q,D,a,b,c,d,hp,hk,hc,he,rfl⟩

theorem TameQuadratic.nonzero (hχ : TameQuadratic π χ) {z : F} (hz : z ≠ 0) :
    χ z ≠ 0 := by
  have he : χ z * χ z⁻¹ = 1 := by rw [← hχ.1, mul_inv_cancel₀ hz, hχ.one]
  exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)

theorem StandardSection.support_iff (hf : StandardSection π χ i f) (hχ : TameQuadratic π χ) :
    f G ≠ 0 ↔ InStandardCell π i G := by
  refine ⟨hf.2.2 G, ?_⟩
  rintro ⟨P,Q,D,a,b,c,d,hp,hk,hc,hd,rfl⟩
  rw [hf.1.2.2 _ _ _ _ hk (fun i j => by simpa using hc i j),
    hf.1.2.1 _ _ _ hp, hf.2.1, mul_one]
  exact mul_ne_zero (hχ.nonzero (hd.map (algebraMap O F)).ne_zero)
    (hχ.nonzero ((isUnit_iff_isUnit_det _).mp (long_parabolic_det hp)).ne_zero)

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

theorem InStandardCell.index_unique (hp : Irreducible π) (hi : InStandardCell π i G)
    (hj : InStandardCell π j G) : i = j := by
  obtain ⟨_,h₁⟩ := hi.transports (fun _ => 1)
  obtain ⟨_,h₂⟩ := hj.transports (fun _ => 1)
  obtain ⟨_,h₃⟩ := h₁.reverse
  have hm : UnitParameter O (fun _ : F => 1) := by constructor <;> intros <;> simp
  obtain ⟨P,Q,D,a,b,c,d,hp',hk,hc,he,_⟩ := h₃.trans h₂ hp.not_isUnit hm (fun _ _ => rfl)
  exact InStandardCell.weyl_eq (F := F) hp
    ⟨P,Q,D,a,b,c,d,hp',hk,hc,(long_level_units hp.not_isUnit hk hc 0).2,he⟩

theorem weyl_partition (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (hg : G ∈ symplecticGroup (Fin n) F) :
    ∃! t, InStandardCell π t G := by
  obtain ⟨X,z,hz,h₁⟩ := move_to_bigCell
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero) hg
  obtain ⟨t,v,hv,h₂⟩ := openCell_coordinates hp ht X
  have hs := standardSection_tame hp hχ t
  have hcell : InStandardCell π t G := by
    apply (hs.support_iff hχ).mp
    rw [h₁ _ _ hs.1, h₂ _ _ hχ hs.1, weylValue, hs.2.1, mul_one]
    exact mul_ne_zero (hχ.nonzero hz) (hχ.nonzero hv)
  exact ⟨t,hcell,fun _ h => h.index_unique hp hcell⟩

end RamifiedSiegelSeries.Local

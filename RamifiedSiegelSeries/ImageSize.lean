module

public import RamifiedSiegelSeries.HyperbolicPlane
public import RamifiedSiegelSeries.Fiber
public import RamifiedSiegelSeries.LevelTransfer

/-! # The image-size weight under congruence and change of level -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Function

private theorem range_card {A B D E : Type*} (f : A → B) (g : D → E)
    (l : B → E) (r : D → A) (hl : Injective l) (hr : Surjective r)
    (h : ∀ x, g x = l (f (r x))) :
    Nat.card (Set.range g) = Nat.card (Set.range f) := by
  let F : Set.range f → Set.range g := fun y =>
    ⟨l y.val, by
      obtain ⟨a, ha⟩ := y.property
      obtain ⟨x, hx⟩ := hr a
      exact ⟨x, by rw [h, hx, ha]⟩⟩
  symm
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro x y hxy
    exact Subtype.ext (hl (congrArg Subtype.val hxy))
  · rintro ⟨y,x,rfl⟩
    exact ⟨⟨f (r x), r x, rfl⟩, Subtype.ext (h x).symm⟩

variable {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}

theorem imageSize_congr {g : Matrix (Fin n) (Fin n) R} (hg : IsUnit g)
    (S : Matrix (Fin n) (Fin n) R) :
    imageSize (g*S*gᵀ) = imageSize S := by
  refine range_card S.mulVecLin (g*S*gᵀ).mulVecLin g.mulVec gᵀ.mulVec
    (mulVec_injective_of_isUnit hg) ?_ ?_
  · obtain ⟨u, rfl⟩ := hg
    intro v
    refine ⟨(↑u⁻¹ : Matrix (Fin n) (Fin n) R)ᵀ *ᵥ v, ?_⟩
    rw [mulVec_mulVec, ← transpose_mul, Units.inv_mul, transpose_one, one_mulVec]
  · intro v
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem imageSize_invariant (π : R) (c n : ℕ) (w : ℕ → ℂ) :
    Invariant π c (fun S : Sym n R => w (imageSize S.val)) := by
  intro g hg _ S
  exact congrArg w (imageSize_congr hg S.val)

theorem imageSize_lift (ι : R' →+ R) (ρ : R →+* R')
    (hι : Injective ι) (hρ : Surjective ρ) (hm : ∀ (x : R') (y : R), ι x * y = ι (x * ρ y))
    (S : Sym n R') : imageSize (levelLift ι S).val = imageSize S.val := by
  refine range_card S.val.mulVecLin (levelLift ι S).val.mulVecLin
    (fun v i => ι (v i)) (fun v i => ρ (v i)) ?_ ?_ ?_
  · exact fun _ _ h => funext fun i => hι (congrFun h i)
  · intro v
    choose f hf using fun i => hρ (v i)
    exact ⟨f, funext hf⟩
  · intro v
    funext i
    simp only [mulVecLin_apply, mulVec, dotProduct, levelLift_apply, hm, map_sum]

end RamifiedSiegelSeries.Local

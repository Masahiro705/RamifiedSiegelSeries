module

public import RamifiedSiegelSeries.TrivialEquation
public import RamifiedSiegelSeries.QuadraticExists
public import RamifiedSiegelSeries.GunjiRank

/-!
# Quadratic cancellation and the denominator exponent

A pointwise product of normalized sections removes the unit character.
Consequently the support of every trivial section is exactly one
Gunji rank and the weight on that support is a pure monomial.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {ω : F → ℂ} {n r : ℕ}

theorem parameter_factor (π : O) [Finite (Level π 1)] (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (n : ℕ) (s : ℂ) (x : F) :
    centered π 1 n s x = ω x * centered π ω n s x := by
  by_cases hx : x = 0
  · simp [hx,centered]
  rw [centered,centered,inducing,inducing,ite_eq_right hx,ite_eq_right hx,
    ← mul_assoc,← sq,hsq _ hx,Pi.one_apply]

theorem standard_factor (hp : Irreducible π) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (s : ℂ) (t : Fin (n+1)) :
    sectionAt π (1 : F → ℂ) s t = fun g =>
      standardSection π ω t g * sectionAt π ω s t g := by
  have ha := standardSection_tame hp hω t
  have hb := sectionAt_standard hp hω s t
  have hc := standard F hp s t
  apply hc.unique
  refine ⟨⟨hc.1.1, ?_, ?_⟩, ?_, fun g hg => ha.2.2 g (left_ne_zero_of_mul hg)⟩
  · intro A B D h g
    dsimp only
    rw [ha.1.2.1 _ _ _ h,hb.1.2.1 _ _ _ h,parameter_factor π hsq]
    ring
  · intro A B C D h hC g
    dsimp only
    rw [ha.1.2.2 _ _ _ _ h hC,hb.1.2.2 _ _ _ _ h hC,parameter_factor π hsq]
    ring
  dsimp only
  rw [ha.2.1,hb.2.1,one_mul]

theorem section_monomial (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (ht : IsUnit (2:O)) [∀ k, Fintype (Level π k)]
    (S : Sym n (Level π r)) :
    ∃ (j : Fin (n+1)) (k : ℕ), n - j.val ≤ k ∧ k ≤ r * (n-j.val) ∧
      (∀ a, GunjiRank S a ↔ a = n-j.val) ∧
      ∀ (t : Fin (n+1)) (s : ℂ), sectionWeight π (sectionAt π (1 : F → ℂ) s t) r S =
        if j = t then ((centered π (1 : F → ℂ) n s (algebraMap O F π))⁻¹)^k else 0 := by
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic F hp ht
  obtain ⟨j,k,u,hl,hh,H⟩ := openCell_denominator (F := F) hp ht r (symRep π r S)
  refine ⟨j,k,hl,hh,?_,?_⟩
  · obtain ⟨a,w,hw,hs,_,hr⟩ := GunjiRank.weights hp ht hω S
    have he : j = a := by
      by_contra h
      have eq := hs a
      rw [sectionWeight,H _ _ hω (standardSection_tame hp hω a).1,weylValue,
        (standardSection_tame hp hω a).weyl_apply hp j,ite_eq_right h,mul_zero,ite_eq_left rfl] at eq
      exact hw eq.symm
    rw [he]
    exact hr
  intro t s
  have hm := inverseNorm_spec F hp
  rw [sectionWeight,standard_factor hp hω hsq]
  dsimp only
  rw [H _ _ hω (standardSection_tame hp hω t).1,
    H _ _ (hω.inducing_tame hp hm n s) (sectionAt_standard hp hω s t).1,
    weylValue,weylValue,(standardSection_tame hp hω t).weyl_apply hp j,
    (sectionAt_standard hp hω s t).weyl_apply hp j,parameter_factor π hsq,hπ,
    centered,inducing_unit hm n s u.isUnit,inv_one,one_pow,one_mul]
  split
  · rw [mul_one,mul_one,mul_one,← mul_assoc,← sq,hω.2.2.1 _ u.isUnit,one_mul]
  simp

end RamifiedSiegelSeries.Local.Trivial

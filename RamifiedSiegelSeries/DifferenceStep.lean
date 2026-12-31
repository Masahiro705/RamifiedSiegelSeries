module

public import RamifiedSiegelSeries.DifferenceGaussian

/-! # The two surviving unit layers for a one-step difference -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ r, Fintype (Level π r)] {m e : ℕ} {p : Params} {a : O}

omit [IsDiscreteValuationRing O] [IsFractionRing O F] in
theorem split_two_layers (hψ : ConductorZero π ψ) (χ : F → ℂ)
    (b : Fin m → O) (a : O) (e : ℕ) :
    let f := shellTerm hψ χ b (π^e*a) (π^(e+1)*a) (e+2)
    levelDifference hψ χ b (π^e*a) (π^(e+1)*a) (e+2) =
      (∑ x, if firstResidue π e x = 0 then 0 else f (timesPi π (e+1) x)) +
      ∑ x, if firstResidue π (e+1) x = 0 then 0 else f x := by
  intro f
  change (∑ x, f x) = _
  have he (x : Level π (e+1)) (hx : firstResidue π e x = 0) :
      f (timesPi π (e+1) x) = 0 := by
    have hz : residue π (e+1) (π^e*a) * x = 0 := by
      rw [mul_comm (π^e), map_mul, map_pow, mul_assoc,
        (residue_annihilator hψ.ne e x).mpr ((firstResidue_eq_zero _ _ _).mp hx),mul_zero]
    simp only [f,shellTerm,← neg_mul,level_phase]
    simp only [neg_mul,hz,map_mul (residue π (e+1)) (π^(e+1)),
      map_pow,residue_pow_zero,zero_mul,sub_self]
  have h : (∑ x, if firstResidue π e x = 0 then 0 else f (timesPi π (e+1) x)) =
      ∑ y, if firstResidue π (e+1) y = 0 then f y else 0 := by
    refine Fintype.sum_of_injective (timesPi π (e+1)) (timesPi_injective hψ.ne _) _ _ ?_ ?_
    · intro y hy
      exact ite_eq_right (fun h => hy ((timesPi_range _ _ _).mp ((firstResidue_eq_zero _ _ _).mp h)))
    · intro x
      rw [ite_eq_left ((firstResidue_eq_zero π (e+1) _).mpr ((timesPi_range _ _ _).mpr ⟨x,rfl⟩))]
      by_cases hx : firstResidue π e x = 0
      · rw [ite_eq_left hx,he x hx]
      exact ite_eq_right hx
  rw [h,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> simp

def oneStepCoeff (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v : ℂ) (e : ℕ) : ℂ :=
  Insertion.P p A u (e+1) * (U p (r A (e+1)) - V p (r A (e+1)) v) +
  Insertion.P p A u (e+2) * V p (r A (e+2)) v

theorem levelDifference_one_step (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ)
    (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    {A : Fin m → ℕ} {α : Fin m → O} (hα : ∀ i, IsUnit (α i))
    (ha : IsUnit a) (hA : ∀ i, A i ≤ e+1) :
    levelDifference hψ χ (diagonalData π A α) (π^e*a) (π^(e+1)*a) (e+2) =
      oneStepCoeff p A (signs χ α) (χ (algebraMap O F (-a))) e := by
  have hq0 : p.q ≠ 0 := hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h₁ := gaussian_layer hp ht hψ hχ hq hg hpi hα hA (Nat.le_succ _)
    (timesPi π (e+1)) (timesPi_injective hp.ne_zero _)
    (by simpa using timesPi_range π (e+1)) (by intro; simp) (π^e*a) (π^(e+1)*a)
  have h₂ := gaussian_layer hp ht hψ hχ hq hg hpi hα
    (fun i => (hA i).trans (Nat.le_succ _)) le_rfl id Function.injective_id
    (by simp) (by simp) (π^e*a) (π^(e+1)*a)
  rw [layerSum_inside hp hψ hχ hq,layerSum_edge hp hψ hχ hq hg _ _ ha,
    ← mul_sub, mul_left_comm] at h₁
  rw [layerSum_deep hp hψ χ _ _ ha,sub_zero,layerSum_edge hp hψ hχ hq hg _ _ ha,
    mul_left_comm] at h₂
  rw [split_two_layers,oneStepCoeff]
  congr 1
  · apply mul_right_cancel₀ (pow_ne_zero (e+1) hq0)
    exact h₁.trans (mul_comm _ _)
  · apply mul_right_cancel₀ (pow_ne_zero (e+2) hq0)
    exact h₂.trans (mul_comm _ _)

end RamifiedSiegelSeries.Local

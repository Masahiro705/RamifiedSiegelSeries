module

public import RamifiedSiegelSeries.TrivialDifference

/-!
# The two adjacent Gaussian layers for the trivial character

Removing the quadratic character on the pivot changes the argument of
the digit sum from r to r+1, since the residue character squares to one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ r, Fintype (Level π r)] {m k n e : ℕ} {a : O} {σ : ℂ} {ω : F → ℂ} {p : Params}

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hω : TameQuadratic π ω)
    (hπ : ω (algebraMap O F π) = 1)
    (hpiv : ∀ n (x : Level π n), pivotValue π (centered π (1 : F → ℂ) m (center m σ)) n x =
      pivotValue π ω n x * pivotValue π χ n x)
    (hu : ∀ a : O, IsUnit a → ω (algebraMap O F a) = χ (algebraMap O F a))
    (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    {A : Fin m → ℕ} {α : Fin m → O} (hα : ∀ i, IsUnit (α i))
    (hA : ∀ i, A i ≤ k+1) (hk : k+1 ≤ n)
    (ι : Level π (k+1) → Level π n) (hi : Function.Injective ι)
    (him : ∀ y, residue π n (π^(n-(k+1))) ∣ y ↔ ∃ z, ι z = y)
    (hr : ∀ a, ι (residue π (k+1) a) = residue π n (π^(n-(k+1))*a))

include hp ht hχ hω hπ hpiv hu hq hg hpi hα hA hk hi him hr

theorem pivot_gaussian (x : Level π (k+1)) (hx : firstResidue π k x ≠ 0) :
    shearFactor (hψ.level n) (residue π n ∘ diagonalData π A α) (ι x) *
        pivotValue π (centered π (1 : F → ℂ) m (center m σ)) n (ι x) * p.q^(k+1) =
      Insertion.P p A (signs χ α) (k+1) *
        digitWeight π χ (r A (k+1)+1) (firstResidue π k x) := by
  rw [hpiv,mul_left_comm,mul_assoc,
    Local.pivot_gaussian hp ht hψ hχ hq hg hpi hα hA hk ι hi him hr x hx,mul_left_comm]
  obtain ⟨a,rfl⟩ := residue_surjective _ _ x
  rw [firstResidue_residue] at hx ⊢
  have ha := unit_of_first_ne hp hx
  rw [hr,pivotValue_layer hp hω hk ha,hπ,inv_one,one_pow,one_mul,hu a ha,
    digitWeight,digitWeight,hχ.residue_apply hp ha,pow_succ _ (r A (k+1)+1),mul_comm (χ _)]

theorem gaussian_layer (d d' : O) :
    (∑ x, if firstResidue π k x = 0 then 0
      else shellTerm hψ (centered π (1 : F → ℂ) m (center m σ)) (diagonalData π A α) d d' n (ι x)) * p.q^(k+1) =
    Insertion.P p A (signs χ α) (k+1) *
      (layerSum hψ χ (r A (k+1)+1) k d' - layerSum hψ χ (r A (k+1)+1) k d) := by
  rw [sum_mul,layerSum,layerSum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    simp [hx]
  rename_i hx
  have he (c : O) : hψ.level n (-(residue π n c * ι x)) =
      hψ.level (k+1) (-residue π (k+1) c * x) := by
    obtain ⟨a,rfl⟩ := residue_surjective _ _ x
    rw [hr,← map_mul,← map_neg,hψ.level_apply,← map_neg,← map_mul,hψ.level_apply,
      ← map_pow,show π^n = π^(n-(k+1))*π^(k+1) by rw [← pow_add,Nat.sub_add_cancel hk]]
    simp only [map_mul,map_neg,map_pow]
    field_simp [hψ.map_ne]
  rw [shellTerm,he,he,← mul_sub,← mul_assoc (Insertion.P _ _ _ _),
    ← pivot_gaussian hp ht hψ hχ hω hπ hpiv hu hq hg hpi hα hA hk ι hi him hr x hx]
  ring

def oneStepCoeff (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v : ℂ) (e : ℕ) : ℂ :=
  Insertion.P p A u (e+1) * (U p (r A (e+1)+1) - V p (r A (e+1)+1) v) +
  Insertion.P p A u (e+2) * V p (r A (e+2)+1) v

omit hA hk hi him hr in
theorem levelDifference_one_step
    (ha : IsUnit a) (hA : ∀ i, A i ≤ e+1) :
    levelDifference hψ (centered π (1 : F → ℂ) m (center m σ)) (diagonalData π A α) (π^e*a) (π^(e+1)*a) (e+2) =
      oneStepCoeff p A (signs χ α) (χ (algebraMap O F (-a))) e := by
  have hq0 : p.q ≠ 0 := hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h₁ := gaussian_layer hp ht hψ hχ hω hπ hpiv hu hq hg hpi hα hA (Nat.le_succ _)
    (timesPi π (e+1)) (timesPi_injective hp.ne_zero _)
    (by simpa using timesPi_range π (e+1)) (by intro; simp) (π^e*a) (π^(e+1)*a)
  have h₂ := gaussian_layer hp ht hψ hχ hω hπ hpiv hu hq hg hpi hα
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

end RamifiedSiegelSeries.Local.Trivial

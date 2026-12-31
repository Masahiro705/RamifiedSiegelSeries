module

public import RamifiedSiegelSeries.DifferenceLayer
public import RamifiedSiegelSeries.QuadraticAverage

/-! # Gaussian evaluation of the distinguished row

The depth coordinate is k+1. The ambient quotient may have larger level n.
Each term on the shell becomes a scalar times a character of the first
digit, before the final one-dimensional Fourier sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ r, Fintype (Level π r)] {m k n : ℕ} {p : Params}

def diagonalData (π : O) (A : Fin m → ℕ) (α : Fin m → O) (i : Fin m) := π^A i * α i

def signs (χ : F → ℂ) (α : Fin m → O) (i : Fin m) := χ (algebraMap O F (-α i))

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    {A : Fin m → ℕ} {α : Fin m → O} (hα : ∀ i, IsUnit (α i))
    (hA : ∀ i, A i ≤ k+1) (hk : k+1 ≤ n)
    (ι : Level π (k+1) → Level π n) (hi : Function.Injective ι)
    (him : ∀ y, residue π n (π^(n-(k+1))) ∣ y ↔ ∃ z, ι z = y)
    (hr : ∀ a, ι (residue π (k+1) a) = residue π n (π^(n-(k+1))*a))

include hp ht hχ hq hg hpi hα hA hk hi him hr

theorem pivot_gaussian (x : Level π (k+1)) (hx : firstResidue π k x ≠ 0) :
    shearFactor (hψ.level n) (residue π n ∘ diagonalData π A α) (ι x) *
        pivotValue π χ n (ι x) * p.q^(k+1) =
      Insertion.P p A (signs χ α) (k+1) * digitWeight π χ (r A (k+1)) (firstResidue π k x) := by
  obtain ⟨a,rfl⟩ := residue_surjective _ _ x
  rw [firstResidue_residue] at hx ⊢
  have ha := unit_of_first_ne hp hx
  have hz : p.z ≠ 0 := fun h => (hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by
    simp [Params.q,h])
  have hh (y : Level π n) : ι (residue π (k+1) a) ∣ y ↔ ∃ z, ι z = y := by
    rw [hr,map_mul, ← him]
    constructor
    · exact fun h => (dvd_mul_right _ _).trans h
    · intro h
      exact (ha.map (residue π n)).dvd_mul_right.mp (mul_dvd_mul_right h _)
  rw [shearFactor_prod _ _ _ _ ι hi hh, hr, pivotValue_layer hp hχ hk ha, hpi,
    digitWeight, hχ.residue_apply hp ha, ← Nat.card_eq_fintype_card (α := Level π (k+1)),
    level_card hp.ne_zero, Nat.cast_pow, ← hq]
  refine Eq.trans ?_ (layer_product p hz A (signs χ α) _ hA (χ (algebraMap O F a)))
  congr 3
  refine prod_congr rfl fun i _ => ?_
  have h := hA i
  have he : -(residue π n (diagonalData π A α i) * residue π n (π^(n-(k+1))*a)) =
      residue π n (π^(n-(k+1-A i)) * (-α i*a)) := by
    rw [← map_mul, ← map_neg,diagonalData,show n-(k+1-A i) = A i + (n-(k+1)) by omega,pow_add]
    congr 1
    ring
  simp only [Function.comp_apply,he]
  rw [quadratic_average hp ht hχ hψ hq ((hα i).neg.mul ha) (by omega),
    ← hg, mul_div_cancel_left₀ _ hz, map_mul, hχ.1]
  rfl

def shellTerm (hψ : ConductorZero π ψ) (χ : F → ℂ)
    (b : Fin m → O) (d d' : O) (n : ℕ) (x : Level π n) : ℂ :=
  (hψ.level n (-(residue π n d'*x)) - hψ.level n (-(residue π n d*x))) *
    shearFactor (hψ.level n) (residue π n ∘ b) x * pivotValue π χ n x

theorem gaussian_layer (d d' : O) :
    (∑ x, if firstResidue π k x = 0 then 0
      else shellTerm hψ χ (diagonalData π A α) d d' n (ι x)) * p.q^(k+1) =
    Insertion.P p A (signs χ α) (k+1) *
      (layerSum hψ χ (r A (k+1)) k d' - layerSum hψ χ (r A (k+1)) k d) := by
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
    ← pivot_gaussian hp ht hψ hχ hq hg hpi hα hA hk ι hi him hr x hx]
  ring

end RamifiedSiegelSeries.Local

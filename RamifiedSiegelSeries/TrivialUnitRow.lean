module

public import RamifiedSiegelSeries.TrivialGenerator

/-! # The all-unit pivot with no twist on the Weyl section -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ r, Fintype (Level π r)] {m : ℕ} {a : O} {σ : ℂ} {ω : F → ℂ} {p : Params}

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
    (ha : IsUnit a)

def unitFactor (p : Params) (u : Fin m → ℂ) (v : ℂ) :=
  Insertion.P p 0 u 1 * V p (m+1) v

include hp ht hχ hω hπ hpiv hu hq hg hpi hα ha

theorem unit_gaussian (Y : ℂ) :
    (∑ x, hψ.level 1 (-(residue π 1 a * x)) *
      (shearFactor (hψ.level 1) (residue π 1 ∘ α) x *
        (if x = 0 then 1 else pivotValue π (centered π (1 : F → ℂ) m (center m σ)) 1 x * Y))) =
      1 + unitFactor p (signs χ α) (χ (algebraMap O F (-a))) * Y := by
  have hq0 : p.q ≠ 0 := hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h : firstResidue π 0 = RingHom.id (Level π 1) := by
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := residue_surjective _ _ x
    rfl
  have he : diagonalData π (0 : Fin m → ℕ) α = α := by ext; simp [diagonalData]
  have hr : r (0 : Fin m → ℕ) 1 = m := by simp [r]
  have hs := layerSum_edge hp hψ hχ hq hg (m+1) 0 ha
  rw [pow_zero,one_mul,pow_one] at hs
  trans ∑ x : Level π 1, ((if x = 0 then 1 else 0) +
    (Insertion.P p 0 (signs χ α) 1 * Y / p.q) *
      (digitWeight π χ (m+1) (firstResidue π 0 x) * hψ.level 1 (-residue π 1 a * x)))
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx,shearFactor_zero,AddChar.map_zero_eq_one]
    have hh : firstResidue π 0 x ≠ 0 := by simpa [h]
    have H := pivot_gaussian hp ht hψ hχ hω hπ hpiv hu hq hg hpi hα (A := 0) (k := 0)
      (fun i => by simp) le_rfl id Function.injective_id (by simp) (by simp) x hh
    rw [he,hr,pow_one p.q] at H
    simp only [id_eq] at H
    rw [ite_eq_right hx,ite_eq_right hx,zero_add,neg_mul]
    field_simp
    linear_combination Y * hψ.level 1 (-(residue π 1 a * x)) * H
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum, ← layerSum,hs,unitFactor]
  field_simp

theorem unit_generator_step (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (Y : ℂ) :
    coeff hψ (Fin.cons a α) 0 σ Y =
      (1 + unitFactor p (signs χ α) (χ (algebraMap O F (-a))) * Y) *
        coeff hψ α 0 σ Y := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have ht' : IsUnit (2:Level π 1) := by simpa only [map_ofNat] using ht.map (residue π 1)
  have hb (x : Level π 1) (i : Fin m) (z : Level π 1) (h : (residue π 1 ∘ α) i*z = 0) :
      x ∣ z := by
    rw [((hα i).map (residue π 1)).mul_left_cancel (h.trans (mul_zero _).symm)]
    exact dvd_zero _
  have he : reduceMatrix π 1 (diagonal (Fin.cons a α)) =
      diagonal (Fin.cons (residue π 1 a) (residue π 1 ∘ α)) := by
    rw [reduceMatrix, diagonal_map (map_zero _)]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  have he' : reduceMatrix π 1 (diagonal α) = diagonal (residue π 1 ∘ α) :=
    diagonal_map (map_zero (residue π 1))
  rw [← unit_gaussian hp ht hψ hχ hω hπ hpiv hu hq hg hpi hα ha,coeff,coeff,periodSum,periodSum,he,he',
    weightedSum_border,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [shear_average (hψ.primitive hm 0) ht' (hb x) _
    (borderSlice_shift _ _ _ (gen_shear hp ht hω hsq _ _))]
  simp only [borderSlice,gen_weight hp ht hω hsq,weightedSum,mul_assoc,mul_sum]
  rw [χAt_eq π (1 : F → ℂ) m]

omit hpiv hu hq hg hpi hχ in
theorem coeff_unit {z : ℂ} (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (σ Y : ℂ) :
    coeff hψ (Fin.cons a α) 0 σ Y =
      (1 + unitFactor (seriesParams hψ ω z σ) (signs ω α) (ω (algebraMap O F (-a))) * Y) *
        coeff hψ α 0 σ Y := by
  let χ := centered π ω m (center m σ)
  let p := seriesParams hψ ω z σ
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) m (center m σ)
  have he (u : O) (hu : IsUnit u) : χ (algebraMap O F u) = ω (algebraMap O F u) :=
    inducing_unit (inverseNorm_spec F hp) _ _ hu
  have hg : p.z * p.g = rankOneGauss hψ χ (-1) := by
    rw [rankOneGauss_eq (χ := ω) hp hψ he]
    unfold p seriesParams
    dsimp only
    rw [Subsingleton.elim (Fintype.ofFinite (Level π 1)) (inferInstance : Fintype (Level π 1))]
    change z * (rankOneGauss hψ ω (-1) / z) = _
    exact mul_div_cancel₀ _ hz0
  have hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T := by
    dsimp only [χ]
    rw [centered_shift _ _ _ hψ.map_ne, (inverseNorm_spec F hp).2.2,
      Complex.ofReal_natCast,mul_inv]
    simp [p,seriesParams,Complex.cpow_neg]
  have hu : signs χ α = signs ω α := funext fun i => he _ (hα i).neg
  have H := unit_generator_step hp ht hψ (χ := χ) hc hω hπ (σ := σ)
    (pivot_factor hsq _ _) (fun a ha => (he a ha).symm) (p := p) hz hg hpi hα ha hsq Y
  rw [hu,he _ ha.neg] at H
  exact H

end RamifiedSiegelSeries.Local.Trivial

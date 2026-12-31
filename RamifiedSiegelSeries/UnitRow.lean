module

public import RamifiedSiegelSeries.UnitGenerator

/-! # Elimination for the all-unit initial condition -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] {m : ℕ}

theorem generator_weight (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : TameQuadratic π χ) (Y : ℂ) {r : ℕ} (x : Level π r) (S : Sym m (Level π r)) :
    sectionWeight π (generator π χ Y (m+1)) r (border x 0 S) =
      (if x = 0 then 1 else pivotValue π χ r x * Y) *
        sectionWeight π (generator π χ Y m) r S := by
  let a := if x = 0 then (0 : O) else Quotient.out x
  have ha : residue π r a = x := by
    unfold a
    split
    · simp_all
    exact Ideal.Quotient.mk_out _
  let z := (algebraMap O F π ^ r)⁻¹ * algebraMap O F a
  have hz (hx : x ≠ 0) : z ∉ Set.range (algebraMap O F) := by
    rintro ⟨b,hb⟩
    have hn : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
    apply hx
    rw [← ha,residue_zero_iff]
    refine ⟨b,IsFractionRing.injective O F ?_⟩
    rw [map_mul,map_pow,hb]
    exact (mul_inv_cancel_left₀ (pow_ne_zero _ hn) _).symm
  have hz0 : z = 0 ↔ x = 0 := by
    constructor
    · intro he
      exact by_contra fun hx => hz hx ⟨0,(map_zero _).trans he.symm⟩
    intro hx
    simp [z,a,hx]
  have hr : reduceSym π r (border a 0 (symRep π r S)) = border x 0 S := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ha]
    rename_i i j
    exact congrArg (fun M : Sym m (Level π r) => M.val i j) (reduceSym_symRep π r S)
  have he : fractionSym F π r (border a 0 (symRep π r S)) =
      border z 0 (fractionSym F π r (symRep π r S)) := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [z]
  rw [← hr, (generator_ramified hp hχ Y _).toSiegel.sectionWeight_reduce hp.ne_zero, he,
    generator_border hp ht hχ Y (fun h => hz (mt hz0.mpr h))]
  simp only [hz0]
  by_cases hx : x = 0
  · rw [ite_eq_left hx,ite_eq_left hx]
    rfl
  simp only [ite_eq_right hx, z,a,pivotValue]
  rfl

theorem shearFactor_zero {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (b : Fin m → R) : shearFactor ψ b 0 = 1 := by
  have h (y : Fin m → R) : (∀ i, (0 : R) ∣ y i) ↔ y = 0 := by
    simp [funext_iff]
  simp only [shearFactor,h]
  simp [phaseShift,AddChar.map_zero_eq_one]

variable [∀ k, Fintype (Level π k)] {p : Params} {α : Fin m → O} {a : O}
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)

def unitFactor (p : Params) (u : Fin m → ℂ) (v : ℂ) :=
  Insertion.P p 0 u 1 * V p m v

include hp ht hχ hq hg hpi hα ha

theorem unit_gaussian (Y : ℂ) :
    (∑ x, hψ.level 1 (-(residue π 1 a * x)) *
      (shearFactor (hψ.level 1) (residue π 1 ∘ α) x *
        (if x = 0 then 1 else pivotValue π χ 1 x * Y))) =
      1 + unitFactor p (signs χ α) (χ (algebraMap O F (-a))) * Y := by
  have hq0 : p.q ≠ 0 := hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h : firstResidue π 0 = RingHom.id (Level π 1) := by
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := residue_surjective _ _ x
    rfl
  have he : diagonalData π (0 : Fin m → ℕ) α = α := by ext; simp [diagonalData]
  have hr : r (0 : Fin m → ℕ) 1 = m := by simp [r]
  have hs := layerSum_edge hp hψ hχ hq hg m 0 ha
  rw [pow_zero,one_mul,pow_one] at hs
  trans ∑ x : Level π 1, ((if x = 0 then 1 else 0) +
    (Insertion.P p 0 (signs χ α) 1 * Y / p.q) *
      (digitWeight π χ m (firstResidue π 0 x) * hψ.level 1 (-residue π 1 a * x)))
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx,shearFactor_zero,AddChar.map_zero_eq_one]
    have hh : firstResidue π 0 x ≠ 0 := by simpa [h]
    have H := pivot_gaussian hp ht hψ hχ hq hg hpi hα (A := 0) (k := 0)
      (fun i => by simp) le_rfl id Function.injective_id (by simp) (by simp) x hh
    rw [he,hr,pow_one p.q] at H
    simp only [id_eq] at H
    rw [ite_eq_right hx,ite_eq_right hx,zero_add,neg_mul]
    field_simp
    linear_combination Y * hψ.level 1 (-(residue π 1 a * x)) * H
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum, ← layerSum,hs,unitFactor]
  field_simp

theorem unit_generator_step (Y : ℂ) :
    periodSum hψ (diagonal (Fin.cons a α)) (generator π χ Y (m+1)) 1 =
      (1 + unitFactor p (signs χ α) (χ (algebraMap O F (-a))) * Y) *
        periodSum hψ (diagonal α) (generator π χ Y m) 1 := by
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
  rw [← unit_gaussian hp ht hψ hχ hq hg hpi hα ha,periodSum,periodSum,he,he',
    weightedSum_border,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [shear_average (hψ.primitive hm 0) ht' (hb x) _
    (borderSlice_shift _ _ _ ((generator_ramified hp hχ Y _).border_shear hp hχ _))]
  simp only [borderSlice,generator_weight hp ht hχ,weightedSum,mul_assoc,mul_sum]

end RamifiedSiegelSeries.Local

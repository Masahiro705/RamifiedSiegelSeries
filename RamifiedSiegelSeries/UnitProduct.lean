module

public import RamifiedSiegelSeries.UnitRow

/-! # Factorized generating function of the all-unit initial values

Each pair of consecutive steps contributes an even factor. With odd
rank a linear factor survives, depending on the product of unit signs.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion
open scoped Classical

variable {m n : ℕ} {p : Params}

def unitProduct (p : Params) (u : Fin m → ℂ) (Y : ℂ) :=
  (∏ j ∈ range (m/2), (1 - ((p.z*p.g)^(2*j+1) * (p.pi*p.T*Y))^2)) *
    if m%2 = 1 then 1 + (p.z*p.g)^m * (∏ i, u i) * (p.pi*p.T*Y) else 1

theorem unitFactor_parity (hz : p.z ≠ 0) (u : Fin m → ℂ) (v : ℂ) :
    unitFactor p u v = if m%2 = 1 then
        -((p.z*p.g)^m * (∏ i, u i) * (p.pi*p.T))
      else (p.z*p.g)^(m+1) * (v * ∏ i, u i) * (p.pi*p.T) := by
  simp only [unitFactor,Insertion.P,Pi.zero_apply,sum_const_zero,zero_add,pow_one,
    one_mul,Nat.sub_zero,show 1%2 = 1 by decide,ite_true,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,V,Insertion.L,Params.q,mul_pow]
  split <;> simp only [pow_succ] <;> field_simp

theorem unitProduct_cons (hz : p.z ≠ 0) (u : Fin m → ℂ) (v Y : ℂ) (hu : ∀ i, u i ^ 2 = 1) :
    unitProduct p (Fin.cons v u) Y = (1 + unitFactor p u v * Y) * unitProduct p u Y := by
  rw [unitProduct,unitProduct,unitFactor_parity hz,Fin.prod_univ_succ]
  by_cases h : m%2 = 1
  · have hs : (∏ i, u i)^2 = 1 := by rw [← prod_pow]; simp [hu]
    simp only [ite_eq_left h,ite_eq_right (show ¬(m+1)%2 = 1 by omega),
      show (m+1)/2 = m/2+1 by omega,prod_range_succ,show 2*(m/2)+1 = m by omega,mul_one]
    generalize (∏ j ∈ range (m/2), (1 - ((p.z*p.g)^(2*j+1) * (p.pi*p.T*Y))^2)) = b
    linear_combination b * ((p.z*p.g)^m * (p.pi*p.T*Y))^2 * hs
  · simp only [ite_eq_right h,ite_eq_left (show (m+1)%2 = 1 by omega),
      show (m+1)/2 = m/2 by omega,Fin.cons_zero,Fin.cons_succ]
    ring

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F]

theorem periodSum_generator_empty [Fintype (Level π 1)]
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ)
    (α : Fin 0 → O) (Y : ℂ) :
    periodSum hψ (diagonal α) (generator π χ Y 0) 1 = 1 := by
  let S : Sym 0 O := ⟨0,isSymm_zero⟩
  rw [periodSum,weightedSum,sum_eq_single (reduceSym π 1 S)]
  · rw [(generator_ramified hp hχ Y _).toSiegel.sectionWeight_reduce hp.ne_zero]
    have he : fractionSym F π 1 S =
        (⟨diagonal (fun _ => 0),isSymm_diagonal _⟩ : Sym 0 F) :=
      Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [he,generator_diag hp hχ _ _ 0 le_rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)]
    simp [pair,hχ.one,AddChar.map_zero_eq_one]
  · exact fun X _ h => (h (Subtype.ext (Matrix.ext fun i => Fin.elim0 i))).elim
  · simp

theorem periodSum_unitProduct [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    (α : Fin m → O) (hα : ∀ i, IsUnit (α i)) (Y : ℂ) :
    periodSum hψ (diagonal α) (generator π χ Y m) 1 = unitProduct p (signs χ α) Y := by
  induction m with
  | zero =>
    rw [periodSum_generator_empty hp hψ hχ]
    simp [unitProduct]
  | succ m ih =>
    have hz : p.z ≠ 0 := fun h => (hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by
      simp [Params.q,h])
    let β := fun i : Fin m => α i.succ
    have hb (i : Fin m) : IsUnit (β i) := hα _
    have he : Fin.cons (α 0) β = α := by
      ext i
      cases i using Fin.cases <;> simp [β]
    have hs : signs χ α = Fin.cons (χ (algebraMap O F (-α 0))) (signs χ β) := by
      ext i
      cases i using Fin.cases <;> simp [β,signs]
    rw [hs,unitProduct_cons hz (signs χ β) _ _ (fun i => hχ.2.2.1 _ (hb i).neg),
      ← he,unit_generator_step hp ht hψ hχ hq hg hpi hb (hα 0),ih β hb]
    simp

open MeasureTheory
variable [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin m) → F)} [μ.IsAddLeftInvariant] {z : ℂ}

/-- The all-unit generating function in the original local normalization.
Setting G = z * p.g gives the Gauss sum with G² = ω(-1) q. -/
theorem siegel_unit_product
    (hl : MeasurableSet (haarLattice O F m)) (hv : μ (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (α : Fin m → O) (hα : ∀ i, IsUnit (α i)) (σ Y : ℂ) :
    (∑ t : Fin (m+1), Y^(m-t.val) * uncenteredSeries π μ ψ (diagonal α) ω σ t) =
      unitProduct (seriesParams hψ ω z σ) (signs ω α) Y := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let χ := centered π ω m (center m σ)
  let p := seriesParams hψ ω z σ
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) m (center m σ)
  have he (u : O) (hu : IsUnit u) : χ (algebraMap O F u) = ω (algebraMap O F u) :=
    inducing_unit (inverseNorm_spec F hp) _ _ hu
  have hg : p.z * p.g = rankOneGauss hψ χ (-1) := by
    rw [rankOneGauss_eq (χ := ω) hp hψ he]
    change z * (rankOneGauss hψ ω (-1) / z) = _
    exact mul_div_cancel₀ _ hz0
  have hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T := by
    dsimp only [χ]
    rw [centered_shift _ _ _ hψ.map_ne,(inverseNorm_spec F hp).2.2,Complex.ofReal_natCast,mul_inv]
    simp [p,seriesParams,Complex.cpow_neg]
  have hu : signs χ α = signs ω α := funext fun i => he _ (hα i).neg
  have hb : PolarBound π 0 (diagonal α) := PolarBound.diag_of_dvd ht (fun i => (hα i).dvd)
  rw [← hu, ← periodSum_unitProduct hp ht hψ (χ := χ) hc (p := p) hz hg hpi α hα]
  simp only [uncenteredSeries,siegelSeries_eq_periodSum hl hv hp ht hω hψ hb,periodSum,
    weightedSum,sectionWeight,generator,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.SectionDual
public import RamifiedSiegelSeries.StableEquation

/-! # Evaluation and functional equation of the stable rank-one series

These statements use ordinary Haar measures and the actual covariance
conditions. Neither absolute convergence nor analytic continuation is
assumed. The stabilization bound is the sharp shell h+1 for C = π^h b.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Filter
open scoped Topology

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {χ χ' : F → ℂ} {ψ : AddChar F ℂ} {r h : ℕ} {f : Block 1 F → ℂ}
    {C : Matrix (Fin 1) (Fin 1) O} {b : O}

def rankOneTransform (π : O) (χ χ' : F → ℂ) (f : Block 1 F → ℂ) : Block 1 F → ℂ :=
  rankOneSection O χ' (f (bigCell (symOne 0)))
    ((χ (-1) / (Nat.card (Level π 1) : ℂ)) * f 1)

def symOneEquiv (R : Type*) [CommRing R] : R ≃ Sym 1 R where
  toFun := symOne
  invFun := fun S => S.val 0 0
  left_inv _ := rfl
  right_inv S := Subtype.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl)

theorem rankOneFinite_period [Fintype (Level π r)] [DecidableEq (Level π r)]
    (hψ : ConductorZero π ψ) (C : Matrix (Fin 1) (Fin 1) O) (f : Block 1 F → ℂ) :
    rankOneFinite hψ (C 0 0) f r = periodSum hψ C f r := by
  refine Fintype.sum_equiv (symOneEquiv _) _ _ fun x => ?_
  simp only [pair, Fin.sum_univ_one, reduceMatrix_apply, neg_mul]
  rfl

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

theorem rankOneTransform_ramified (hp : Irreducible π) (hχ' : TameQuadratic π χ')
    (χ : F → ℂ) (f : Block 1 F → ℂ) : RamifiedSection π 1 χ' (rankOneTransform π χ χ' f) :=
  rankOneSection_ramified hp hχ'.1 hχ'.2.1 hχ'.2.2.1 _ _

variable [MeasurableSpace F] [MeasurableAdd F] {μ : Measure (Sym2 (Fin 1) → F)}
    [μ.IsAddLeftInvariant]

theorem rankOneTruncated [∀ m, Fintype (Level π m)]
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hf : RamifiedSection π 1 χ f) (hχ : TameQuadratic π χ)
    (hC : C 0 0 = π^h*b) (hb : IsUnit b) (r : ℕ) :
    truncatedSeries π r μ ψ C f =
      f (bigCell (symOne 0)) + if r ≤ h then 0 else rankOneCoeff hψ χ h b * f 1 := by
  classical
  rw [truncatedSeries_eq hl hv hψ C hf.toSiegel.mul_unipotent, ← rankOneFinite_period, hC,
    rankOneFinite_formula hp hψ hf hχ hb]

variable [Fintype (Level π 1)]

theorem rankOneSeries (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hf : RamifiedSection π 1 χ f) (hχ : TameQuadratic π χ)
    (hC : C 0 0 = π^h*b) (hb : IsUnit b) :
    stableSeries π μ ψ C f = f (bigCell (symOne 0)) + rankOneCoeff hψ χ h b * f 1 := by
  let _ : ∀ m, Fintype (Level π m) := fun m => @Fintype.ofFinite _ (level_finite hp.ne_zero m)
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop h] with r hr
  rw [rankOneTruncated hl hv hp hψ hf hχ hC hb, ite_eq_right hr.not_ge]
  congr 3
  apply Subsingleton.elim

theorem rankOneFunctionalEquation
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hf : RamifiedSection π 1 χ f) (hχ : TameQuadratic π χ) (hχ' : TameQuadratic π χ')
    (he : ∀ a : O, IsUnit a → χ' (algebraMap O F a) = χ (algebraMap O F a))
    (hd : χ (algebraMap O F π) * χ' (algebraMap O F π) = (Nat.card (Level π 1) : ℂ)^2)
    (hC : C 0 0 = π^h*b) (hb : IsUnit b) :
    stableSeries π μ ψ C (rankOneTransform π χ χ' f) =
      rankOneCoeff hψ χ' h b * stableSeries π μ ψ C f := by
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hg := rankOneCoeff_product hp hψ hχ hχ' he hd h hb
  rw [rankOneSeries hl hv hp hψ (rankOneTransform_ramified hp hχ' χ f) hχ' hC hb,
    rankOneSeries hl hv hp hψ hf hχ hC hb, rankOneTransform, rankOneSection_w O hχ'.one,
    rankOneSection_id O hχ'.one, ← hg, mul_div_cancel_left₀ _ hq]
  ring

end RamifiedSiegelSeries.Local

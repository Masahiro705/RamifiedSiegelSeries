module

public import RamifiedSiegelSeries.WeylLaurent

/-! # Centered scalar and matrix in degree one

The two standard sections give the entries of the Fourier row, respectively
a finite Gauss sum times a monomial and the constant 1. The resulting
functional equation is defined at every complex parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ω : F → ℂ} {s β : ℂ} {ψ : AddChar F ℂ}
    {C : Matrix (Fin 1) (Fin 1) O} {b : O} {h : ℕ}

theorem weyl_zero (R : Type*) [CommRing R] (n : ℕ) : weyl R (0 : Fin (n+1)) = 1 := by
  simp [weyl, fromBlocks_one]

theorem weylValue_one_eq (O : Type*) [CommRing O] [Algebra O F] (f : Block 1 F → ℂ) :
    weylValue O f = weylPair f := by
  funext i
  fin_cases i
  · change f ((weyl O (0 : Fin 2)).map (algebraMap O F)) = f 1
    rw [weyl_map, weyl_zero]
  · change f ((weyl O (Fin.last 1)).map (algebraMap O F)) = f (bigCell (symOne 0))
    rw [weyl_map, long_weyl, symOne_zero]
    rfl

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)]

theorem sectionAt_weylPair (hp : Irreducible π) (hω : TameQuadratic π ω)
    (s : ℂ) (j : Fin 2) : weylPair (sectionAt π ω s j) = fun i => if i=j then 1 else 0 := by
  rw [← weylValue_one_eq O]
  exact funext ((sectionAt_standard hp hω s j).weyl_apply hp)

theorem centered_neg_one (hp : Irreducible π) (ω : F → ℂ) (n : ℕ) (s : ℂ) :
    centered π ω n s (-1) = ω (-1) := by
  have he : algebraMap O F (-1) = -1 := by simp
  rw [← he, centered, inducing_unit (inverseNorm_spec F hp) n s isUnit_one.neg]

/-- The Gauss sum formula at a coefficient π^h b. -/
def rankOneFactor (hψ : ConductorZero π ψ) (ω : F → ℂ) (h : ℕ) (b : O) (s : ℂ) : ℂ :=
  let _ := Fintype.ofFinite (Level π 1)
  rankOneCoeff hψ (centered π ω 1 s) h b

theorem centered_one_dual (hp : Irreducible π)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (s : ℂ) :
    centered π ω 1 s (algebraMap O F π) * centered π ω 1 (-s) (algebraMap O F π) =
      (Nat.card (Level π 1) : ℂ)^2 := by
  have hm := inverseNorm_spec F hp
  have H := hω.inducing_tame hp hm 1 s
  have hπ := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  rw [centered, centered, hω.inducing_dual hp hm hsq 1 s _ hπ, H.map_inv hπ, ← mul_assoc,
    mul_inv_cancel₀ (H.nonzero hπ), one_mul, hm.2.2, Complex.ofReal_natCast]

theorem rankOneFactor_monomial (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (h : ℕ) (b : O) (s : ℂ) :
    rankOneFactor hψ ω h b s = rankOneFactor hψ ω h b 0 *
      ((Nat.card (Level π 1) : ℂ) ^ (-s))^(h+1) := by
  let _ := Fintype.ofFinite (Level π 1)
  have hm := inverseNorm_spec F hp
  have H := hω.inducing_tame hp hm 1 s
  have H' := hω.inducing_tame hp hm 1 0
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h0 : inducing ω (inverseNorm π F) 1 s (algebraMap O F π) =
      inducing ω (inverseNorm π F) 1 0 (algebraMap O F π) *
        (Nat.card (Level π 1) : ℂ)^s := by
    simp only [inducing, ite_eq_right hψ.map_ne, hm.2.2, Complex.ofReal_natCast, zero_add]
    rw [Complex.cpow_add _ _ hq]
    ring
  have hz := pow_ne_zero (h+1) hψ.map_ne
  simp only [rankOneFactor, rankOneCoeff, centered]
  rw [rankOneGauss_eq (χ := inducing ω (inverseNorm π F) 1 0) hp hψ
      (fun a ha => by rw [inducing_unit hm 1 0 ha, inducing_unit hm 1 s ha]),
    H.map_inv hz, H'.map_inv hz, H.map_pow, H'.map_pow, h0, mul_pow, mul_inv,
    Complex.cpow_neg, inv_pow]
  ring

theorem rankOneFactor_product (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (h : ℕ) (hb : IsUnit b) (s : ℂ) :
    rankOneFactor hψ ω h b s * rankOneFactor hψ ω h b (-s) =
      ω (-1) / (Nat.card (Level π 1) : ℂ) := by
  let _ := Fintype.ofFinite (Level π 1)
  have hm := inverseNorm_spec F hp
  have H := hω.inducing_tame hp hm 1 s
  have hd := centered_one_dual hp hω hsq s
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_comm]
  exact (rankOneCoeff_product hp hψ H (hω.inducing_tame hp hm 1 (-s))
    (fun a ha => by rw [inducing_unit hm 1 (-s) ha, inducing_unit hm 1 s ha]) hd h hb).trans
      (centered_neg_one hp ω 1 s)

variable [MeasurableSpace F] {μ : Measure (Sym2 (Fin 1) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hC : C 0 0 = π^h*b) (hb : IsUnit b)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1) / (Nat.card (Level π 1) : ℂ))

include hl hv hp hω

include hsq hβ in
theorem intertwiningMatrix_one [MeasurableAdd₂ F] [MeasurableMul F]
    (hs : 0 < s.re) (u : ℂ) :
    intertwiningMatrix π μ ω s = rawMatrix (Nat.card (Level π 1)) u β 1 := by
  have hm := inverseNorm_spec F hp
  have hr : AbsoluteRegion π 1 (centered π ω 1 s) :=
    hω.inducing_absolute hp hm hsq (by norm_num; linarith)
  ext i j
  change weylValue O (intertwiner μ (sectionAt π ω s j)) i = _
  rw [weylValue_one_eq, rankOne_integral_matrix (sectionAt_standard hp hω s j).1 hl hv hp
    (hω.inducing_tame hp hm 1 s) hr u (hβ.trans (by rw [centered_neg_one hp ω 1 s])),
    sectionAt_weylPair hp hω]
  simp [Matrix.mulVec, dotProduct]

include hψ hC hb

theorem siegelSeries_one [MeasurableAdd F] (s : ℂ) :
    siegelSeries π μ ψ C ω s = ![rankOneFactor hψ ω h b s, 1] := by
  let _ := Fintype.ofFinite (Level π 1)
  funext j
  have h0 : sectionAt π ω s j 1 = if (0 : Fin 2)=j then 1 else 0 :=
    congrFun (sectionAt_weylPair hp hω s j) 0
  have h1 : sectionAt π ω s j (bigCell (symOne 0)) = if (1 : Fin 2)=j then 1 else 0 :=
    congrFun (sectionAt_weylPair hp hω s j) 1
  rw [siegelSeries, rankOneSeries hl hv hp hψ (sectionAt_standard hp hω s j).1
    (hω.inducing_tame hp (inverseNorm_spec F hp) 1 s) hC hb, h0, h1]
  fin_cases j <;> simp [rankOneFactor, centered]

include hsq

/-- Direct evaluation of the local coefficient on its initial half-plane. -/
theorem localCoefficient_one [MeasurableAdd₂ F] [MeasurableMul F]
    (hs : 0 < s.re) :
    localCoefficient π μ ψ C ω s = rankOneFactor hψ ω h b (-s) := by
  let _ := Fintype.ofFinite (Level π 1)
  have hm := inverseNorm_spec F hp
  have H := hω.inducing_tame hp hm 1 s
  have H' : TameQuadratic π (centered π ω 1 (-s)) := hω.inducing_tame hp hm 1 (-s)
  have hr : AbsoluteRegion π 1 (centered π ω 1 s) :=
    hω.inducing_absolute hp hm hsq (by norm_num; linarith)
  have he (a : O) (ha : IsUnit a) :
      centered π ω 1 (-s) (algebraMap O F a) = centered π ω 1 s (algebraMap O F a) := by
    rw [centered, centered, inducing_unit hm 1 (-s) ha, inducing_unit hm 1 s ha]
  have hd := centered_one_dual hp hω hsq s
  have hj := sectionAt_standard hp hω s (1 : Fin 2)
  have hw : (longSection O (centered π ω 1 s) : Block 1 F → ℂ) = sectionAt π ω s (1 : Fin 2) :=
    (longSection_standard 1 hp.not_isUnit H.unitParameter H.2.1 H.2.2.1).unique hj
  rw [localCoefficient, hw]
  trans stableSeries π μ ψ C
    (rankOneTransform π (centered π ω 1 s) (centered π ω 1 (-s)) (sectionAt π ω s (1 : Fin 2)))
  · unfold stableSeries truncatedSeries
    rw [funext (rankOne_integral_cell hj.1 hl hv hp H hr H' he hd)]
  rw [rankOneFunctionalEquation hl hv hp hψ hj.1 H H' he hd hC hb]
  change rankOneFactor hψ ω h b (-s) * siegelSeries π μ ψ C ω s 1 = _
  rw [siegelSeries_one hl hv hp hψ hC hb hω]
  exact mul_one _

include hβ

/-- The functional equation with explicit matrix and scalar in degree one.
Both sides exist unconditionally in s. -/
theorem functional_equation_one [MeasurableAdd F] (s u : ℂ) (j : Fin 2) :
    ∑ i, rawMatrix (Nat.card (Level π 1)) u β 1 i j * siegelSeries π μ ψ C ω (-s) i =
      rankOneFactor hψ ω h b (-s) * siegelSeries π μ ψ C ω s j := by
  rw [rawMatrix_one, siegelSeries_one hl hv hp hψ hC hb hω,
    siegelSeries_one hl hv hp hψ hC hb hω, Fin.sum_univ_two, hβ,
    ← rankOneFactor_product hp hψ hω hsq h hb s]
  fin_cases j <;> simp [mul_comm]

end RamifiedSiegelSeries.Local

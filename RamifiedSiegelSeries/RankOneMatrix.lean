module

public import RamifiedSiegelSeries.SectionSeries
public import RamifiedSiegelSeries.HaarOneConvergence
public import RamifiedSiegelSeries.HaarOuter

/-! # Degree one: from the integral to the original matrix

The two diagonal entries vanish by ramification. The normalization is
β² = χ(−1)/q, with q the residue cardinality and mass(O) = 1.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {χ χ' : F → ℂ} {f : Block 1 F → ℂ} {ψ : AddChar F ℂ}
    {C : Matrix (Fin 1) (Fin 1) O}

theorem TameQuadratic.unitParameter (hχ : TameQuadratic π χ) : UnitParameter O χ := by
  refine ⟨hχ.1,fun a ha => ?_⟩
  have hs := congrArg norm (hχ.2.2.1 a ha)
  rw [Complex.norm_pow, norm_one] at hs
  nlinarith [norm_nonneg (χ (algebraMap O F a))]

theorem TameQuadratic.nontrivial (hχ : TameQuadratic π χ) :
    ∃ u : Oˣ, χ (algebraMap O F (u : O)) ≠ 1 := by
  obtain ⟨a,⟨u,rfl⟩,h⟩ := hχ.2.2.2
  exact ⟨u,h⟩

/-- This specialization of the terminating series is constant in u. -/
theorem rawMatrix_one (q : ℝ) (u β : ℂ) :
    rawMatrix q u β 1 = !![0, 1; β^2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rawMatrix, rawEntry, rawPrefactor, rawScalar, rawSeries, rawTerm, cPoch,
      Normalization.poch, Finset.sum_range_succ]

def weylPair (f : Block 1 F → ℂ) : CVec 1 :=
  ![f 1, f (bigCell (symOne 0))]

theorem rankOneTransform_matrix (π : O) (hχ' : TameQuadratic π χ')
    (χ : F → ℂ) (f : Block 1 F → ℂ) (q : ℝ) (u : ℂ) {β : ℂ}
    (hβ : β^2 = χ (-1) / (Nat.card (Level π 1) : ℂ)) :
    weylPair (rankOneTransform π χ χ' f) = (rawMatrix q u β 1) *ᵥ weylPair f := by
  rw [rawMatrix_one, hβ]
  ext i
  fin_cases i <;> simp [-symOne_zero, weylPair, rankOneTransform, rankOneSection_id O hχ'.one,
    rankOneSection_w O hχ'.one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem dual_scalar_one (hχ : TameQuadratic π χ) (hχ' : TameQuadratic π χ')
    (he : ∀ a : O, IsUnit a → χ' (algebraMap O F a) = χ (algebraMap O F a))
    (hd : χ (algebraMap O F π) * χ' (algebraMap O F π) = (Nat.card (Level π 1) : ℂ)^2)
    {r : ℕ} {x : F} {u : Oˣ} (hu : algebraMap O F (u : O) = algebraMap O F π ^ r * x) :
    χ (x⁻¹) * ((Nat.card (Level π 1) : ℂ) ^ (2*r))⁻¹ = χ' x := by
  have hx : x ≠ 0 := fun h =>
    (u.isUnit.map (algebraMap O F)).ne_zero (hu.trans (by rw [h,mul_zero]))
  have hs : χ x * χ' x * (Nat.card (Level π 1) : ℂ) ^ (2*r) = 1 := by
    have hh : χ (algebraMap O F u) * χ' (algebraMap O F u) = 1 := by
      rw [he _ u.isUnit, ← sq, hχ.2.2.1 _ u.isUnit]
    rw [hu, hχ.1, hχ'.1, hχ.map_pow, hχ'.map_pow] at hh
    rw [pow_mul, ← hd, mul_pow, ← hh]
    ring
  rw [hχ.map_inv hx, ← mul_inv]
  exact (eq_inv_of_mul_eq_one_left (by rw [← mul_assoc, mul_comm (χ' x)]; exact hs)).symm

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin 1) → F)} [μ.IsAddLeftInvariant]

theorem rankOne_integral_matrix (hf : RamifiedSection π 1 χ f)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hp : Irreducible π) (hχ : TameQuadratic π χ) (hr : AbsoluteRegion π 1 χ)
    (u : ℂ) {β : ℂ} (hβ : β^2 = χ (-1) / (Nat.card (Level π 1) : ℂ)) :
    weylPair (intertwiner μ f) =
      (rawMatrix (Nat.card (Level π 1)) u β 1) *ᵥ weylPair f := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  rw [← rankOneTransform_matrix π hχ χ _ _ _ hβ]
  unfold weylPair rankOneTransform
  rw [hf.intertwiner_one hp hl hv hχ.1 hχ.nontrivial (hf.integrable_one hp hl hv hχ.unitParameter hr),
    hf.intertwiner_w hp hl hv hχ.1 hχ.nontrivial (hf.integrable_w hp hl hv hχ.unitParameter hr),
    rankOneSection_id O hχ.one, rankOneSection_w O hχ.one]

theorem rankOne_integral_cell (hf : RamifiedSection π 1 χ f)
    (hl : MeasurableSet (haarLattice O F 1)) (hv : μ (haarLattice O F 1) = 1)
    (hp : Irreducible π) (hχ : TameQuadratic π χ) (hr : AbsoluteRegion π 1 χ)
    (hχ' : TameQuadratic π χ')
    (he : ∀ a : O, IsUnit a → χ' (algebraMap O F a) = χ (algebraMap O F a))
    (hd : χ (algebraMap O F π) * χ' (algebraMap O F π) = (Nat.card (Level π 1) : ℂ)^2)
    (X : Sym 1 F) :
    intertwiner μ f (bigCell X) = rankOneTransform π χ χ' f (bigCell X) := by
  classical
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  obtain ⟨x,rfl⟩ := (symOneEquiv F).surjective X
  change intertwiner μ f (bigCell (symOne x)) = rankOneTransform π χ χ' f (bigCell (symOne x))
  rw [(rankOneTransform_ramified hp hχ' χ f).one_cell hp x, rankOneTransform,
    rankOneSection_id O hχ'.one, rankOneSection_w O hχ'.one]
  split
  · rename_i hx
    rw [hf.intertwiner_inner hx, hf.intertwiner_w hp hl hv hχ.1 hχ.nontrivial
      (hf.integrable_w hp hl hv hχ.unitParameter hr)]
  · rename_i hx
    obtain ⟨r,u,hu⟩ := one_exact_denominator hp hx
    rw [hf.intertwiner_outer hp hl hv hχ.1 hχ.nontrivial
      (hf.integrable_one hp hl hv hχ.unitParameter hr) hx hu, dual_scalar_one hχ hχ' he hd hu]

end RamifiedSiegelSeries.Local

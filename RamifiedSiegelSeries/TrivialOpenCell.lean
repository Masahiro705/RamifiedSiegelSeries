module

public import RamifiedSiegelSeries.TrivialSections

/-!
# Open cell and stabilized Fourier expansion for trivial level character

Reduction only calls for the square of the inducing parameter on
units to be one. This includes the case of the trivial character.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {χ : F → ℂ} {f : Block n F → ℂ}

theorem integral_congruence (hf : RamifiedSection π 1 χ f)
    (hχ : (∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1)) (g : Matrix (Fin n) (Fin n) O)
    (hg : IsUnit g) (X : Sym n F) :
    f (bigCell (congruence (g.map (algebraMap O F)) X)) = f (bigCell X) := by
  have hu : IsUnit (g.map (algebraMap O F)) := hg.map (algebraMap O F).mapMatrix
  have hgt := (isUnit_transpose g).mpr hg
  rw [← bigCell_levi _ hu, ← transpose_map, ← map_levi _ _ hgt,
    hf.2.2 _ _ _ _ (levi_symplectic gᵀ hgt) (by simp), hf.toSiegel.levi_mul _ hu, det_transpose,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← mul_assoc, ← sq,
    hχ _ ((isUnit_iff_isUnit_det _).mp hg), one_mul]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

/-- One chart works simultaneously for every character quadratic on units and
every section. The scalar is the product of the nonintegral pivots. -/
theorem openCell_coordinates (hp : Irreducible π) (ht : IsUnit (2:O)) (X : Sym n F) :
    ∃ (t : Fin (n+1)) (z : F), z ≠ 0 ∧
      ∀ (χ : F → ℂ) (f : Block n F → ℂ), (∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1) →
        RamifiedSection π 1 χ f → f (bigCell X) = χ z * weylValue O f t := by
  obtain ⟨g,l,v,A,hg,hl,hv,hz,he⟩ := Elim.diagonal_reduction hp ht X
  refine ⟨⟨n-l,by omega⟩,∏ i : Fin n, if i.val < l then v i else 1, ?_, fun χ f hχ hf => ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split
    · rename_i hi
      exact fun h => hv i hi ⟨0, by rw [h, map_zero]⟩
    · exact one_ne_zero
  · rw [← integral_congruence hf hχ g hg X,
      ← bigCell_mul_unipotent ⟨diagonal v, isSymm_diagonal v⟩ (integralSym F A) _ he,
      hf.toSiegel.mul_unipotent]
    exact hf.diagonal_cell hp l hl v hv hz

theorem openCell_expansion (hp : Irreducible π) (ht : IsUnit (2:O))
    (hχ : (∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1)) (hf : RamifiedSection π 1 χ f)
    {basis : Fin (n+1) → Block n F → ℂ} (hs : ∀ t, StandardSection π χ t (basis t))
    (X : Sym n F) :
    f (bigCell X) = ∑ i, weylValue O f i * basis i (bigCell X) := by
  obtain ⟨t,z,_,h⟩ := openCell_coordinates hp ht X
  rw [h _ _ hχ hf, Finset.sum_eq_single t]
  · rw [h _ _ hχ (hs t).1, weylValue, weylValue, (hs t).2.1, mul_one, mul_comm]
  · intro i _ hi
    rw [h _ _ hχ (hs i).1, weylValue, weylValue, (hs i).weyl_apply hp t,
      ite_eq_right (Ne.symm hi), mul_zero, mul_zero]
  · simp

variable {ψ : AddChar F ℂ} {h : ℕ} {C : Matrix (Fin n) (Fin n) O}
    [Finite (Level π 1)] [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}
    [μ.IsAddLeftInvariant]

theorem stableSeries_expansion [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ) (hb : PolarBound π h C)
    (hχ : ∀ a : O, IsUnit a → χ (algebraMap O F a)^2 = 1) (hf : RamifiedSection π 1 χ f)
    {b : Fin (n+1) → Block n F → ℂ} (hs : ∀ t, StandardSection π χ t (b t)) :
    stableSeries π μ ψ C f = ∑ i, weylValue O f i * stableSeries π μ ψ C (b i) := by
  classical
  let d := cutoff h 1 h
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero d)
  have he : (2:O) ∣ π^h ∨ h ≤ h := Or.inr le_rfl
  have H (g : Block n F → ℂ) (hg : RamifiedSection π 1 χ g) :
      stableSeries π μ ψ C g = periodSum hψ C g d := by
    rw [← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1)
      hg.toSiegel.cellLaws hb he d le_rfl]
    exact truncatedSeries_eq hl hv hψ C hg.toSiegel.mul_unipotent
  rw [H f hf]
  simp_rw [fun i => H (b i) (hs i).1]
  unfold periodSum weightedSum sectionWeight
  simp_rw [openCell_expansion hp ht hχ hf hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum, mul_assoc]

end RamifiedSiegelSeries.Local.Trivial

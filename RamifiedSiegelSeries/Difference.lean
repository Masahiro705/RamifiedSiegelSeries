module

public import RamifiedSiegelSeries.BorderSection
public import RamifiedSiegelSeries.BorderSum
public import RamifiedSiegelSeries.FiniteCoefficient
public import RamifiedSiegelSeries.Uncentered

/-! # A finite difference formula for the actual ramified Siegel series

We put the varying diagonal entry first. All statements use the same
uncentered exponent in the two ranks. No ordering of the common
diagonal entries is required.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory
open scoped Classical

variable {m e h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {χ ω : F → ℂ}
    {b : Fin m → O} {d d' : O}

theorem level_separation (hp : Irreducible π) {r : ℕ} (hd : π^e ∣ d'-d)
    (hb : ∀ i, b i ∣ π^(e+1)) (x : Level π r)
    (hx : residue π r d' * x ≠ residue π r d * x)
    (i : Fin m) (z : Level π r) (hz : residue π r (b i) * z = 0) : x ∣ z := by
  obtain ⟨X,rfl⟩ := residue_surjective π r x
  obtain ⟨Z,rfl⟩ := residue_surjective π r z
  by_cases h : X ∣ Z
  · exact map_dvd _ h
  obtain ⟨u,hu|hu⟩ := ValuationRing.cond X Z
  · exact (h ⟨u,hu.symm⟩).elim
  have hnu : ¬ IsUnit u := by
    intro h'
    apply h
    rw [← hu]
    exact h'.dvd_mul_right.mp dvd_rfl
  have hπ : π ∣ u := by
    rw [← Ideal.mem_span_singleton, ← hp.maximalIdeal_eq]
    exact hnu
  exfalso
  apply hx
  rw [← sub_eq_zero, ← sub_mul, ← map_sub, ← map_mul, residue_zero_iff]
  rw [← map_mul, residue_zero_iff] at hz
  refine hz.trans ?_
  rw [← hu, mul_left_comm, mul_comm Z]
  exact mul_dvd_mul ((hb i).trans (by rw [pow_succ]; exact mul_dvd_mul hd hπ)) dvd_rfl

def levelDifference (hψ : ConductorZero π ψ) (χ : F → ℂ)
    (b : Fin m → O) (d d' : O) (r : ℕ) [Fintype (Level π r)] : ℂ :=
  differenceFactor (hψ.level r) (residue π r ∘ b) (residue π r d) (residue π r d')
    (pivotValue π χ r)

theorem periodSum_difference (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ)
    (hd : π^e ∣ d'-d) (hb : ∀ i, b i ∣ π^(e+1))
    {t : Fin (m+1)} {f : Block (m+1) F → ℂ} {g : Block m F → ℂ}
    (hf : StandardSection π χ t.castSucc f) (hg : StandardSection π χ t g)
    (h : ℕ) [Fintype (Level π (h+1))] [DecidableEq (Level π (h+1))] :
    periodSum hψ (diagonal (Fin.cons d' b)) f (h+1) -
      periodSum hψ (diagonal (Fin.cons d b)) f (h+1) =
      levelDifference hψ χ b d d' (h+1) * periodSum hψ (diagonal b) g (h+1) := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  let ρ := residue π (h+1)
  have he (a : O) : reduceMatrix π (h+1) (diagonal (Fin.cons a b)) =
      diagonal (Fin.cons (ρ a) (ρ ∘ b)) := by
    rw [reduceMatrix, diagonal_map (map_zero _)]
    congr 1
    funext i
    cases i using Fin.cases <;> simp [ρ]
  have he' : reduceMatrix π (h+1) (diagonal b) = diagonal (ρ ∘ b) := diagonal_map (map_zero ρ)
  rw [periodSum, periodSum, periodSum, he, he, he']
  exact weightedSum_difference (hψ.primitive hm h) (by simpa only [map_ofNat] using ht.map ρ)
    _ _ _ (pivotValue π χ _) (level_separation hp hd hb) (hf.1.border_shear hp hχ _)
    (hf.border_weight hp ht hχ hg _)

omit [IsDiscreteValuationRing O] [IsDomain O] in
theorem PolarBound.diag_of_dvd (ht : IsUnit (2:O)) (hb : ∀ i, b i ∣ π^h) :
    PolarBound π h (diagonal b) := by
  refine (PolarBound.iff_diagonal (C := diagonal b) isUnit_one isUnit_one
    (d := fun i => b i + b i) (by rw [Matrix.one_mul, Matrix.mul_one, diagonal_transpose, ← diagonal_add])).mpr ?_
  intro i
  rw [← two_mul]
  exact ht.dvd_mul_left.mp (mul_dvd_mul_left _ (hb i))

variable [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} {ν : Measure (Sym2 (Fin m) → F)}
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω)

def differenceCoeff (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (ω : F → ℂ) (σ : ℂ) (b : Fin m → O) (d d' : O) (h : ℕ) : ℂ :=
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1))
  levelDifference hψ (centered π ω m (center m σ)) b d d' (h+1)

include hl hv hl' hv' hp ht hψ hω

/-- The coefficient is independent of the Weyl index. One more valuation
step is allowed on the common block, including the boundary case. -/
theorem siegel_difference (hd : π^e ∣ d'-d) (hb : ∀ i, b i ∣ π^(e+1))
    (hb' : ∀ i, b i ∣ π^h) (ha : d ∣ π^h) (ha' : d' ∣ π^h)
    (σ : ℂ) (t : Fin (m+1)) :
    uncenteredSeries π μ ψ (diagonal (Fin.cons d' b)) ω σ t.castSucc -
      uncenteredSeries π μ ψ (diagonal (Fin.cons d b)) ω σ t.castSucc =
    differenceCoeff hp hψ ω σ b d d' h * uncenteredSeries π ν ψ (diagonal b) ω σ t := by
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1))
  have hu (a : O) (ha : a ∣ π^h) : PolarBound π h (diagonal (Fin.cons a b)) := by
    apply PolarBound.diag_of_dvd ht
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => simpa using hb' i
  have hc : centered π ω (m+1) (center (m+1) σ) = centered π ω m (center m σ) := by
    funext z
    simp [centered,inducing,center]
  have hf := sectionAt_standard hp hω (center (m+1) σ) t.castSucc
  rw [hc] at hf
  unfold uncenteredSeries
  rw [siegelSeries_eq_periodSum hl hv hp ht hω hψ (hu _ ha'),
    siegelSeries_eq_periodSum hl hv hp ht hω hψ (hu _ ha),
    siegelSeries_eq_periodSum hl' hv' hp ht hω hψ (PolarBound.diag_of_dvd ht hb')]
  exact periodSum_difference hp ht hψ
    (hω.inducing_tame hp (inverseNorm_spec F hp) m (center m σ)) hd hb hf
    (sectionAt_standard hp hω _ t) h

end RamifiedSiegelSeries.Local

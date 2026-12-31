module

public import RamifiedSiegelSeries.TrivialPolynomial
public import RamifiedSiegelSeries.ExplicitDifference

/-!
# Fourier difference for the trivial character

The quadratic twists of two standard sections cancel pointwise, including
after deletion of a pivot. The finite shear argument therefore works for
the ordinary Siegel series, in every standard coordinate separately.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix MeasureTheory
open scoped Classical

variable {m e h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ}
    {b : Fin m → O} {d d' : O} [Finite (Level π 1)]

theorem pivot_factor (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (m : ℕ) (σ : ℂ) (r : ℕ) (x : Level π r) :
    pivotValue π (centered π (1 : F → ℂ) m (center m σ)) r x =
      pivotValue π ω r x * pivotValue π (centered π ω m (center m σ)) r x :=
  parameter_factor π hsq _ _ _

theorem periodSum_difference (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hd : π^e ∣ d'-d) (hb : ∀ i, b i ∣ π^(e+1))
    (σ : ℂ) (t : Fin (m+1)) (h : ℕ)
    [Fintype (Level π (h+1))] [DecidableEq (Level π (h+1))] :
    let f := sectionAt π (1 : F → ℂ) (center (m+1) σ) t.castSucc
    let g := sectionAt π (1 : F → ℂ) (center m σ) t
    periodSum hψ (diagonal (Fin.cons d' b)) f (h+1) -
      periodSum hψ (diagonal (Fin.cons d b)) f (h+1) =
      levelDifference hψ (centered π 1 m (center m σ)) b d d' (h+1) *
        periodSum hψ (diagonal b) g (h+1) := by
  dsimp only
  obtain ⟨χ,hχ,hsq,_⟩ := exists_tameQuadratic F hp ht
  have hc : centered π χ (m+1) (center (m+1) σ) = centered π χ m (center m σ) := by
    funext z
    simp [centered,inducing,center]
  have hf := sectionAt_standard hp hχ (center (m+1) σ) t.castSucc
  rw [hc] at hf
  have hχ' := hχ.inducing_tame hp (inverseNorm_spec F hp) m (center m σ)
  have hf' := standardSection_tame hp hχ t.castSucc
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
  refine weightedSum_difference (hψ.primitive hm h) (by simpa only [map_ofNat] using ht.map ρ)
    _ _ _ _ (level_separation hp hd hb) ?_ ?_
  · intro u S
    simp only [standard_factor hp hχ hsq]
    exact congrArg₂ (· * ·) (hf'.1.border_shear hp hχ _ _ _) (hf.1.border_shear hp hχ' _ _ _)
  intro x hx S
  simp only [standard_factor hp hχ hsq]
  change sectionWeight π (standardSection π χ t.castSucc) _ _ *
    sectionWeight π (sectionAt π χ (center (m+1) σ) t.castSucc) _ _ =
    _ * (sectionWeight π (standardSection π χ t) _ _ *
      sectionWeight π (sectionAt π χ (center m σ) t) _ _)
  rw [hf'.border_weight hp ht hχ (standardSection_tame hp hχ t) _ _ hx,
    hf.border_weight hp ht hχ' (sectionAt_standard hp hχ _ t) _ _ hx, pivot_factor hsq]
  unfold centered
  ring

variable [MeasurableSpace F] [MeasurableAdd F] {n : ℕ}

theorem period_value {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    {T : Matrix (Fin n) (Fin n) O} (hb : PolarBound π h T)
    [Fintype (Level π (h+1))] [DecidableEq (Level π (h+1))] (s : ℂ) (t : Fin (n+1)) :
    siegelSeries π μ ψ T 1 s t = periodSum hψ T (sectionAt π 1 s t) (h+1) := by
  have hf := (standard F hp s t).1.toSiegel
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
  rw [siegelSeries,← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1)
    hf.cellLaws hb he (h+1) (by simp [cutoff]),truncatedSeries_eq hl hv hψ T hf.mul_unipotent]

variable
    {μ : Measure (Sym2 (Fin (m+1)) → F)} {ν : Measure (Sym2 (Fin m) → F)}
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)

include hl hv hl' hv' hp ht hψ

/-- The coefficient is independent of the Weyl index. One more valuation
step is allowed on the common block, including the boundary case. -/
theorem siegel_difference (hd : π^e ∣ d'-d) (hb : ∀ i, b i ∣ π^(e+1))
    (hb' : ∀ i, b i ∣ π^h) (ha : d ∣ π^h) (ha' : d' ∣ π^h)
    (σ : ℂ) (t : Fin (m+1)) :
    uncenteredSeries π μ ψ (diagonal (Fin.cons d' b)) 1 σ t.castSucc -
      uncenteredSeries π μ ψ (diagonal (Fin.cons d b)) 1 σ t.castSucc =
    differenceCoeff hp hψ 1 σ b d d' h * uncenteredSeries π ν ψ (diagonal b) 1 σ t := by
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1))
  have hu (a : O) (ha : a ∣ π^h) : PolarBound π h (diagonal (Fin.cons a b)) := by
    apply PolarBound.diag_of_dvd ht
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => simpa using hb' i
  unfold uncenteredSeries
  rw [period_value hl hv hp ht hψ (hu _ ha'), period_value hl hv hp ht hψ (hu _ ha),
    period_value hl' hv' hp ht hψ (PolarBound.diag_of_dvd ht hb')]
  exact periodSum_difference hp ht hψ hd hb σ t h

end RamifiedSiegelSeries.Local.Trivial

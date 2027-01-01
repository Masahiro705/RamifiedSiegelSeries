module

public import RamifiedSiegelSeries.ExplicitDifference
public import RamifiedSiegelSeries.GunjiWeight

/-!
# Reduction of the full family of Fourier indices to diagonal indices

At one level above the valuation of the determinant, finite diagonalization
retains every nonzero diagonal component. Lift the components individually
and apply the stabilized finite formula on both sides at that same level.
The resulting diagonal index is independent of the section and parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory
open scoped Classical

variable {n : ℕ}

private theorem pair_congruence_transpose {R : Type*} [CommRing R]
    (B G : Matrix (Fin n) (Fin n) R) (S : Sym n R) :
    pair B (congruence Gᵀ S).val = pair (G * B * Gᵀ) S.val := by
  have he (A C : Matrix (Fin n) (Fin n) R) : pair A C = (A * Cᵀ).trace := by
    simp only [pair,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  simp only [he, congruence, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  rw [trace_mul_comm _ G]
  simp only [Matrix.mul_assoc]

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsFractionRing O F] {π : O} {ψ : AddChar F ℂ}

theorem periodSum_congruent (hψ : ConductorZero π ψ)
    {χ : F → ℂ} (hχ : TameQuadratic π χ)
    {f : Block n F → ℂ} (hf : RamifiedSection π 1 χ f)
    {B D g : Matrix (Fin n) (Fin n) O}
    {r : ℕ} [Fintype (Level π r)] [DecidableEq (Level π r)]
    (hg : IsUnit g)
    (he : reduceMatrix π r g * reduceMatrix π r B * (reduceMatrix π r g)ᵀ =
      reduceMatrix π r D) : periodSum hψ B f r = periodSum hψ D f r := by
  let G := reduceMatrix π r g
  have hG : IsUnit G := hg.map (residue π r).mapMatrix
  have hw (S : Sym n (Level π r)) :
      sectionWeight π f r (congruence Gᵀ S) = sectionWeight π f r S := by
    obtain ⟨T,rfl⟩ : ∃ T : Sym n O, reduceSym π r T = S := ⟨_, reduceSym_symRep _ _ _⟩
    have ht : Gᵀ = reduceMatrix π r gᵀ := transpose_map.symm
    rw [ht, ← reduceSym_congruence,hf.toSiegel.sectionWeight_reduce hψ.ne,
      hf.toSiegel.sectionWeight_reduce hψ.ne,fractionSym_congruence,
      hf.integral_congruence hχ gᵀ ((Matrix.isUnit_transpose _).mpr hg)]
  unfold periodSum weightedSum
  symm
  refine Fintype.sum_bijective (congruence Gᵀ)
    (Finite.injective_iff_bijective.mp (congruence_injective ((isUnit_transpose G).mpr hG)))
    _ _ fun S => ?_
  rw [hw,pair_congruence_transpose, ← he]

variable [IsDiscreteValuationRing O]

private theorem diagonal_lift (hp : Irreducible π) {h : ℕ} {d : Level π (h+1)} (hd : d ≠ 0) :
    ∃ (a : ℕ) (u : O), IsUnit u ∧ a ≤ h ∧ residue π (h+1) (π^a * u) = d := by
  obtain ⟨x,rfl⟩ := residue_surjective π (h+1) d
  have hx : x ≠ 0 := fun he => hd (by rw [he,map_zero])
  obtain ⟨a,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hp
  refine ⟨a,u,u.isUnit,?_,by rw [hu,mul_comm]⟩
  by_contra! hh
  apply hd
  rw [residue_zero_iff,hu]
  exact dvd_mul_of_dvd_right (pow_dvd_pow π hh) _

/-- Every integral symmetric nonsingular index gives the entire same row
of series as a single diagonal index with unit parts. -/
theorem uncenteredSeries_diagonal [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    {ω : F → ℂ} (hω : TameQuadratic π ω)
    (B : Matrix (Fin n) (Fin n) O) (hs : B.IsSymm) (hd : B.det ≠ 0) :
    ∃ (A : Fin n → ℕ) (α : Fin n → O), (∀ i, IsUnit (α i)) ∧ ∀ σ t,
      uncenteredSeries π μ ψ B ω σ t =
        uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t := by
  obtain ⟨h,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hd hp
  have hb : PolarBound π h B := by
    apply PolarBound.of_det_dvd
    rw [hs.eq,← two_smul O B, Matrix.det_smul]
    exact (ht.pow _).dvd_mul_left.mp (mul_dvd_mul_left _ (show B.det ∣ π^h from ⟨u,hu.symm⟩))
  have hn : (reduceMatrix π (h+1) B).det ≠ 0 := by
    change ((residue π (h+1)).mapMatrix B).det ≠ 0
    rw [← RingHom.map_det, ne_eq, residue_zero_iff]
    intro H
    have hh := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
      (H.trans (show B.det ∣ π^h from ⟨u,hu.symm⟩))
    omega
  obtain ⟨g,hg,d,he⟩ := finite_diagonal F hp ht (reduceSym π (h+1) ⟨B,hs⟩)
  let G := reduceMatrix π (h+1) g
  have he' : G * reduceMatrix π (h+1) B * Gᵀ = diagonal d := congrArg Subtype.val he
  have hG : IsUnit G := hg.map (residue π (h+1)).mapMatrix
  have hd' : ∀ i, d i ≠ 0 := by
    intro i hi
    have hzero : (diagonal d).det = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [← he', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hzero
    have hunit := (Matrix.isUnit_iff_isUnit_det G).mp hG
    exact hn (hunit.mul_left_cancel (hunit.mul_right_cancel (by rw [hzero, mul_zero, zero_mul])))
  choose A α hα hA hres using fun i => diagonal_lift hp (hd' i)
  have hdiv (i : Fin n) : diagonalData π A α i ∣ π^h :=
    (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hA i)) _)
  refine ⟨A,α,hα,fun σ t => ?_⟩
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero (h+1))
  unfold uncenteredSeries
  rw [siegelSeries_eq_periodSum hl hv hp ht hω hψ hb,
    siegelSeries_eq_periodSum hl hv hp ht hω hψ (PolarBound.diag_of_dvd ht hdiv)]
  refine periodSum_congruent hψ (hω.inducing_tame hp (inverseNorm_spec F hp) n (center n σ))
    (sectionAt_standard hp hω _ t).1 hg ?_
  exact he'.trans ((congrArg diagonal (funext hres)).symm.trans (diagonal_map (map_zero _)).symm)

end RamifiedSiegelSeries.Local

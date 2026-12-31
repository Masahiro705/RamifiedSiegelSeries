module

public import RamifiedSiegelSeries.GunjiDensity
public import RamifiedSiegelSeries.PartitionCoefficients
public import RamifiedSiegelSeries.QuadraticExists

/-!
# Density interpolation at the integral exponents

Twisting the quadratic character whose value on π is 1 gives the inducing
character with prescribed value on π. The Fourier sums restricted by pivot
count therefore sample the stable Jacquet integral at σ = a+1. In its
half-plane of absolute convergence the same identity holds for the integral
over the full space of symmetric matrices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Finset
open scoped Classical

variable {n r h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ω : F → ℂ} {ψ : AddChar F ℂ}

theorem gunji_twist [Finite (Level π 1)] (hp : Irreducible π)
    (hω : TameQuadratic π ω) (hπ : ω (algebraMap O F π) = 1) (n a : ℕ) :
    let χ := centered π ω n (center n ((a+1 : ℕ) : ℂ))
    TameQuadratic π χ ∧
      (χ (algebraMap O F π))⁻¹ = (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+1) ∧
      ∀ u : O, IsUnit u → χ (algebraMap O F u) = ω (algebraMap O F u) := by
  have hn : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  refine ⟨hω.inducing_tame hp (inverseNorm_spec F hp) _ _,?_,
    fun _ hu => inducing_unit (inverseNorm_spec F hp) _ _ hu⟩
  rw [centered_shift _ _ _ hn,hπ,one_mul,(inverseNorm_spec F hp).2.2,
    Complex.ofReal_natCast,Complex.cpow_natCast,inv_pow]

theorem exists_gunji_character (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    [Finite (Level π 1)] (hp : Irreducible π) (ht : IsUnit (2:O)) (a : ℕ) :
    ∃ χ : F → ℂ, TameQuadratic π χ ∧
      (χ (algebraMap O F π))⁻¹ = (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+1) := by
  obtain ⟨ω,hω,_,hπ⟩ := exists_tameQuadratic F hp ht
  have H := gunji_twist hp hω hπ 0 a
  exact ⟨_,H.1,H.2.1⟩

variable [∀ k, Fintype (Level π k)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hm : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hπ : ω (algebraMap O F π) = 1)
    {C : Matrix (Fin n) (Fin n) O} (hb : PolarBound π h C) (hr : h < r)
    (a : ℕ) (t : Fin (n+1))

include hl hm hp ht hω hπ hb hr

theorem gunjiPartial_siegel :
    gunjiPartial (hψ.level r) (residue π r π) (reduceMatrix π r C) a t =
      rankOneGauss hψ ω (-1)^(n-t.val) *
        uncenteredSeries π μ ψ C ω ((a+1 : ℕ) : ℂ) t := by
  let s := center n ((a+1 : ℕ) : ℂ)
  let χ := centered π ω n s
  obtain ⟨hχ,hv,hu⟩ := gunji_twist hp hω hπ n a
  have hf := (standardSection_tame hp (χ := χ) hχ t).1.toSiegel
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := .inl ht.dvd
  rw [gunjiPartial_periodSum hp ht hψ (χ := χ) hχ a hv,rankOneGauss_eq hp hψ hu,
    ← truncatedSeries_eq hl hm hψ C hf.mul_unipotent,
    eventually_stableSeries hl hm hp hψ (by decide : 0 < 1) hf.cellLaws hb he r
      (by simpa [cutoff] using hr)]
  rfl

theorem gunjiDensity_siegel :
    gunjiDensity (residue π r π) (reduceMatrix π r C) a =
      ∑ j : Fin (n+1), rankOneGauss hψ ω (-1)^(n-j.val) *
        uncenteredSeries π μ ψ C ω ((a+1 : ℕ) : ℂ) j := by
  obtain ⟨hχ,hv,_⟩ := gunji_twist hp hω hπ n a
  rw [gunjiDensity_sum_partials hp ht hψ hχ a hv]
  exact sum_congr rfl fun j _ => gunjiPartial_siegel hl hm hp ht hψ hω hπ hb hr a j

theorem gunjiPartial_integral [MeasurableMul₂ F] (hsq : ∀ x, x ≠ 0 → ω x^2 = 1)
    (ha : (n : ℝ)*(n+1)/2 < (a:ℝ)+1) :
    let f := sectionAt π ω (center n ((a+1 : ℕ) : ℂ)) t
    Integrable (siegelIntegrand ψ C (fun X => f (bigCell X))) μ ∧
    gunjiPartial (hψ.level r) (residue π r π) (reduceMatrix π r C) a t =
      rankOneGauss hψ ω (-1)^(n-t.val) * ramifiedSeries μ ψ C f := by
  have ha' : (n : ℝ)*(n+1)/2 < (center n ((a+1 : ℕ) : ℂ)).re + ((n : ℝ)+1)/2 := by
    simpa [center,Complex.div_ofNat_re] using ha
  have hi := siegelSeries_integral hl hm hp hψ hω hsq ha' C t
  refine ⟨hi.1,?_⟩
  rw [gunjiPartial_siegel hl hm hp ht hψ hω hπ hb hr,uncenteredSeries,hi.2]

omit hb hr in
theorem gunjiPartial_polynomial (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))
    (hpos : 0 < r) (hA : ∀ i, A i < r) :
    gunjiPartial (hψ.level r) (residue π r π)
      (reduceMatrix π r (diagonal (diagonalData π A α))) a t =
    rankOneGauss hψ ω (-1)^(n-t.val) *
      (jacquetPolynomial hl hm hp ht hψ hω A α hα t).eval
        ((Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+1)) := by
  have hb' : PolarBound π (r-1) (diagonal (diagonalData π A α)) :=
    PolarBound.diag_of_dvd ht (fun i => (hα i).dvd_mul_right.mp
      (mul_dvd_mul_right (pow_dvd_pow π (show A i ≤ r-1 by have := hA i; omega)) _))
  have H := jacquetPolynomial_eval hl hm hp ht hψ hω A α hα t ((a+1 : ℕ) : ℂ)
  rw [Complex.cpow_neg,Complex.cpow_natCast,← inv_pow] at H
  rw [gunjiPartial_siegel hl hm hp ht hψ hω hπ hb' (by omega : r-1 < r),H]

omit hb hr in
/-- The full sequence of partial densities determines every coefficient of
the local polynomial. -/
theorem gunjiPartial_polynomial_unique
    (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))
    (hpos : 0 < r) (hA : ∀ i, A i < r) (P : Polynomial ℂ)
    (he : ∀ b : ℕ, gunjiPartial (hψ.level r) (residue π r π)
      (reduceMatrix π r (diagonal (diagonalData π A α))) b t =
      rankOneGauss hψ ω (-1)^(n-t.val) * P.eval ((Nat.card (Level π 1) : ℂ)⁻¹ ^ (b+1))) :
    P = jacquetPolynomial hl hm hp ht hψ hω A α hα t := by
  let q := Nat.card (Level π 1)
  have hq : 1 < (q:ℝ) := by
    exact_mod_cast residue_card_gt_one (π := π)
      (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hi : Function.Injective (fun i : ℕ => (q:ℂ)⁻¹ ^ (i+1)) := by
    intro i j hij
    simp only [inv_pow,_root_.inv_inj] at hij
    apply Nat.succ.inj
    apply (show StrictMono (fun k : ℕ => (q:ℝ)^k) from fun _ _ h =>
      pow_lt_pow_right₀ hq h).injective
    apply Complex.ofReal_injective
    simpa using hij
  have hg : rankOneGauss hψ ω (-1) ≠ 0 := by
    have h2 := hω.gauss_sq hp hψ (isUnit_one (M := O)).neg
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at h2
    exact mul_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') h2.symm
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨i,rfl⟩
  exact mul_left_cancel₀ (pow_ne_zero (n-t.val) hg) ((he i).symm.trans
    (gunjiPartial_polynomial hl hm hp ht hψ hω hπ i t A α hα hpos hA))

end RamifiedSiegelSeries.Local

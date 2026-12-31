module

public import RamifiedSiegelSeries.Orbit
public import RamifiedSiegelSeries.SectionEquation

/-! # Commutation of the neighbour correspondence with the intertwiner

Each translate in the finite sum is integrable at a Weyl representative.
After exchanging summation and integration, covariance allows us to
expand the translated section in the Weyl basis.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open Matrix MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Fintype (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {f : Block n F → ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)

include hl hv hp hω hsq

private theorem orbit_integrable (s : ℂ) (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2)
    (j : Fin (n+1)) {K : Block n O} (hK : K ∈ symplecticGroup (Fin n) O) :
    Integrable (intertwiningKernel (sectionAt π ω s j) (K.map (algebraMap O F))) μ := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  have hi := IsFractionRing.injective O F
  have hd := denominator_of_dvr F hp
  have hf := sectionAt_standard hp hω s j
  have hm := inverseNorm_spec F hp
  refine integrable_of_shellBound hi hp.ne_zero hl hv hd ?_
    (hf.shell_integral hp (hω.inducing_tame hp hm n s).unitParameter
      (hω.inducing_absolute hp hm hsq hr) hK)
  exact (measurable_of_scaled_period hi hp.ne_zero hl hd
    ((map_ne_zero_iff _ hi).mpr hp.ne_zero) (f := fun Y => sectionAt π ω s j
      (bigCell Y * K.map (algebraMap O F))) (hf.1.kernel_period_integral hK)).aestronglyMeasurable

theorem neighbour_intertwiner (d : NeighbourData π n) (s : ℂ)
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) (j : Fin (n+1)) :
    weylValue O (d.act (intertwiner μ (sectionAt π ω s j))) =
      weylValue O (intertwiner μ (d.act (sectionAt π ω s j))) := by
  classical
  funext i
  let K (x : Direction π n) (t : Level π 1) :=
    intertwiningKernel (sectionAt π ω s j) ((weyl O i).map (algebraMap O F) *
      (d.rep x t).map (algebraMap O F))
  have hi (x : Direction π n) (t : Level π 1) : Integrable (K x t) μ := by
    dsimp only [K]
    rw [← Matrix.map_mul]
    exact orbit_integrable hl hv hp hω hsq s hr j
      (mul_mem (weyl_symplectic O i) (d.rep_mem x t))
  have he (y : Sym2 (Fin n) → F) :
      intertwiningKernel (d.act (sectionAt π ω s j)) ((weyl O i).map (algebraMap O F)) y =
        ∑ x, ∑ t, K x t y := by
    simp only [K, intertwiningKernel, NeighbourData.act, Matrix.mul_assoc]
  unfold weylValue intertwiner
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun t _ => hi x t))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (integral_finsetSum _ (fun t _ => hi x t)).symm

include ht

/-- Matrix action on every ramified section in the region of absolute convergence. -/
theorem weylValue_intertwiner (s : ℂ) (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2)
    (hf : RamifiedSection π 1 (centered π ω n s) f) :
    weylValue O (intertwiner μ f) = intertwiningMatrix π μ ω s *ᵥ weylValue O f := by
  funext i
  let w := (weyl O i).map (algebraMap O F)
  have hw : w ∈ symplecticGroup (Fin n) F :=
    SymplecticGroup.map_mem (weyl_symplectic O i) _
  have hχ := hω.inducing_tame hp (inverseNorm_spec F hp) n s
  have he (y : Sym2 (Fin n) → F) : intertwiningKernel f w y =
      ∑ j, weylValue O f j * intertwiningKernel (sectionAt π ω s j) w y :=
    weyl_expansion hp ht hχ hf (sectionAt_standard hp hω s)
      (mul_mem (long_bigCell_mem _) hw)
  change (∫ y, intertwiningKernel f w y ∂μ) =
    ∑ j, intertwiningMatrix π μ ω s i j * weylValue O f j
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ =>
    (intertwiningMatrix_integrable hl hv hp hω hsq hr i j).const_mul (weylValue O f j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mul_comm]
  rfl

/-- A parameter-independent neighbour action on Weyl values commutes
with the integral matrix on each basis vector. -/
theorem intertwining_neighbour (d : NeighbourData π n) (s : ℂ)
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2)
    (A : CVec n → CVec n)
    (he : ∀ r : ℂ, ∀ f : Block n F → ℂ, RamifiedSection π 1 (centered π ω n r) f →
      weylValue O (d.act f) = A (weylValue O f)) (j : Fin (n+1)) :
    A (intertwiningMatrix π μ ω s *ᵥ Pi.single j 1) =
      intertwiningMatrix π μ ω s *ᵥ A (Pi.single j 1) := by
  have hf := sectionAt_standard hp hω s j
  have hw : weylValue O (sectionAt π ω s j) = Pi.single j 1 := by
    funext i
    rw [weylValue, hf.weyl_apply hp i, Pi.single_apply]
  have hdual : RamifiedSection π 1 (centered π ω n (-s))
      (intertwiner μ (sectionAt π ω s j)) := by
    let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
    let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
      (denominator_of_dvr F hp)
    have hm := inverseNorm_spec F hp
    exact hf.1.intertwiner_section hp (by decide) hl hv hm (hω.inducing_dual hp hm hsq n s)
      (fun a ha => by rw [centered, centered, inducing_unit hm n (-s) ha, inducing_unit hm n s ha])
  rw [← hw, ← weylValue_intertwiner hl hv hp ht hω hsq s hr hf.1, ← he (-s) _ hdual,
    neighbour_intertwiner hl hv hp hω hsq d s hr,
    weylValue_intertwiner hl hv hp ht hω hsq s hr (hf.1.neighbour d), he s _ hf.1]

end RamifiedSiegelSeries.Local

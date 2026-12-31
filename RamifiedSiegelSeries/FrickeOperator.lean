module

public import RamifiedSiegelSeries.FrickeWeyl
public import RamifiedSiegelSeries.HeckeScale
public import RamifiedSiegelSeries.WeylParity

/-! # The standard intertwining integral and the Fricke transform

Multiplying every independent symmetric coordinate by π gives the factor
q^(n(n+1)/2). The remaining factor comes from the left parabolic action.
Every manipulation is valid also for the totalized integral.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {n : ℕ} {χ : F → ℂ} {f : Block n F → ℂ}

theorem RamifiedSection.fricke_kernel (hf : RamifiedSection π 1 χ f) (hχ : TameQuadratic π χ)
    (u : Fˣ) (g : Block n F) (y : Sym2 (Fin n) → F) :
    intertwiningKernel (Local.fricke u f) g y = χ (↑u⁻¹:F)^n *
      intertwiningKernel f (similitude u g * weyl F (Fin.last n)) (fun p => (u:F)*y p) := by
  let Y := (symEntryEquiv n F).symm y
  let Z := (symEntryEquiv n F).symm (fun p => (u:F)*y p)
  have hZ : Z.val = (u:F) • Y.val := Matrix.ext fun _ _ => rfl
  have hP : fromBlocks ((u:F) • (1 : Matrix (Fin n) (Fin n) F)) 0 0 ((↑u⁻¹:F) • 1) ∈
      symplecticGroup (Fin n) F := by
    simp [SymplecticGroup.fromBlocks_mem_iff, smul_smul]
  have he : similitude u (bigCell Y) =
      fromBlocks ((u:F) • 1) 0 0 ((↑u⁻¹:F) • 1) * bigCell Z := by
    simp [bigCell,similitude_blocks,fromBlocks_multiply,hZ,smul_smul]
  change f (similitude u (bigCell Y * g) * _) = _ * f (bigCell Z * _)
  rw [similitude_mul, he, Matrix.mul_assoc, Matrix.mul_assoc, hf.2.1 _ _ _ hP,
    det_smul, det_one, Fintype.card_fin, mul_one, hχ.map_pow]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] [Finite (Level π 1)]
    {ω : F → ℂ} {s : ℂ}

theorem fricke_sectionAt (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    {u : Fˣ} (hu : (u:F) = algebraMap O F π)
    (s : ℂ) (j : Fin (n+1)) {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) :
    fricke u (sectionAt π ω s j.rev) g =
      centered π ω n s (-(↑u⁻¹:F))^j.val * sectionAt π ω s j g := by
  have hχ := hω.inducing_tame hp (inverseNorm_spec F hp) n s
  have hf := (sectionAt_standard hp hω s j.rev).1
  rw [weyl_expansion hp ht hχ (hf.fricke hp hχ hu) (sectionAt_standard hp hω s) hg,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hf.fricke_weyl hχ, weylValue, (sectionAt_standard hp hω s j.rev).2.1, mul_one]
  · intro i _ hij
    have he : i.rev ≠ j.rev := fun h => hij (by rw [← Fin.rev_rev i,h,Fin.rev_rev])
    rw [hf.fricke_weyl hχ, weylValue, (sectionAt_standard hp hω s j.rev).weyl_apply hp,
      ite_eq_right he, mul_zero, zero_mul]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π)

include hl hv hp

theorem RamifiedSection.intertwiner_fricke
    (hf : RamifiedSection π 1 χ f) (hχ : TameQuadratic π χ)
    {u : Fˣ} (hu : (u:F) = algebraMap O F π) (g : Block n F) :
    intertwiner μ (Local.fricke u f) g = χ (↑u⁻¹:F)^n *
      ((Nat.card (Level π 1) : ℂ)^(n*(n+1)/2) * Local.fricke u (intertwiner μ f) g) := by
  let _ : ∀ r, Fintype (Level π r) := fun r => @Fintype.ofFinite _ (level_finite hp.ne_zero r)
  have hι := IsFractionRing.injective O F
  have hπ := (map_ne_zero_iff _ hι).mpr hp.ne_zero
  let _ := sigmaFinite_of_lattice hι hp.ne_zero hl hv (denominator_of_dvr F hp)
  let H := intertwiningKernel f (similitude u g * weyl F (Fin.last n))
  rw [intertwiner]
  simp_rw [hf.fricke_kernel hχ, hu]
  rw [integral_const_mul]
  congr 1
  change (∫ y, H (dilate _ hπ y) ∂μ) = _ * ∫ y, H y ∂μ
  rw [integral_dilate hl hv, dilate_lattice_pi hπ, Measure.real, haarBall_volume hι hp.ne_zero hl hv,
    pow_one, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_natCast, Nat.cast_pow]

/-- Point reflection of the integral matrix, before simplifying powers. -/
theorem intertwiningMatrix_fricke_all
    (ht : IsUnit (2:O)) (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (s : ℂ) (i j : Fin (n+1)) :
    centered π ω n s (-(algebraMap O F π)⁻¹)^j.val * intertwiningMatrix π μ ω s i j =
      centered π ω n s ((algebraMap O F π)⁻¹)^n *
        ((Nat.card (Level π 1) : ℂ)^(n*(n+1)/2) *
          (centered π ω n (-s) (-(algebraMap O F π)⁻¹)^i.val *
            intertwiningMatrix π μ ω s i.rev j.rev)) := by
  let _ : ∀ r, Fintype (Level π r) := fun r => @Fintype.ofFinite _ (level_finite hp.ne_zero r)
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  let u := Units.mk0 (algebraMap O F π) ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero)
  let w := (weyl O i).map (algebraMap O F)
  have hw : w ∈ symplecticGroup (Fin n) F := SymplecticGroup.map_mem (weyl_symplectic O i) _
  have hm := inverseNorm_spec F hp
  have hχ := hω.inducing_tame hp hm n s
  have hf := (sectionAt_standard hp hω s j.rev).1
  have hi := hf.intertwiner_section hp (by decide) hl hv hm (hω.inducing_dual hp hm hsq n s)
    (fun a ha => by rw [inducing_unit hm n (-s) ha, centered, inducing_unit hm n s ha])
  have he := RamifiedSection.intertwiner_fricke hl hv hp hf hχ (u := u) rfl w
  have h₁ (y : Sym2 (Fin n) → F) :
      intertwiningKernel (fricke u (sectionAt π ω s j.rev)) w y =
        centered π ω n s (-(↑u⁻¹:F))^j.val * intertwiningKernel (sectionAt π ω s j) w y :=
    fricke_sectionAt hp ht hω rfl s j (mul_mem (long_bigCell_mem _) hw)
  have h₂ := hi.fricke_weyl (hω.inducing_tame hp hm n (-s)) u i
  rw [weylValue] at h₂
  rw [intertwiner, h₂] at he
  simp_rw [h₁] at he
  rw [integral_const_mul] at he
  exact he

end RamifiedSiegelSeries.Local

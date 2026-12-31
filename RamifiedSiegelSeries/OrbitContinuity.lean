module

public import RamifiedSiegelSeries.WeylLaurent
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Continuity of the intertwining integral in its convergence region

Iwasawa decomposition writes each value of the kernel as a constant
times a positive real base raised to the complex parameter. On a strip
the sum of the norms on the two boundary lines is an integrable bound.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open Matrix MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {ω : F → ℂ}

private theorem orbit_section_power (hp : Irreducible π) (ht : IsUnit (2:O))
    (hω : TameQuadratic π ω) (j : Fin (n+1)) {g : Block n F}
    (hg : g ∈ symplecticGroup (Fin n) F) :
    ∃ (c : ℂ) (q : ℝ), 0 < q ∧ ∀ t : ℂ, sectionAt π ω t j g = c * (q : ℂ)^t := by
  obtain ⟨A,B,D,K,hp',hk,rfl⟩ := iwasawa hp ht hg
  have hd := ((isUnit_iff_isUnit_det _).mp (long_parabolic_det hp')).ne_zero
  have hq := (inverseNorm_spec F hp).pos hp hd
  refine ⟨centered π ω n 0 D.det * sectionAt π ω 0 j (K.map (algebraMap O F)),
    inverseNorm π F D.det, hq, fun t => ?_⟩
  rw [(sectionAt_standard hp hω t j).1.2.1 _ _ _ hp', sectionAt_integral hp ht hω t j hk]
  simp only [centered, inducing, ite_eq_right hd, zero_add]
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
  ring

private theorem orbit_strip_bound (c : ℂ) {q : ℝ} (hq : 0 < q)
    {a b : ℝ} {t : ℂ} (ha : a ≤ t.re) (hb : t.re ≤ b) :
    ‖c * (q : ℂ)^t‖ ≤ ‖c * (q : ℂ)^(a : ℂ)‖ + ‖c * (q : ℂ)^(b : ℂ)‖ := by
  rcases le_total q 1 with h|h
  · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq h ha) (norm_nonneg _)
  · apply le_add_of_nonneg_of_le (norm_nonneg _) _
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hb) (norm_nonneg _)

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem intertwiningMatrix_continuousAt
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) {s : ℂ}
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) (i j : Fin (n+1)) :
    ContinuousAt (fun t => intertwiningMatrix π μ ω t i j) s := by
  let r := (n : ℝ)*(n+1)/2 - ((n : ℝ)+1)/2
  have hrs : r < s.re := sub_lt_iff_lt_add.mpr hr
  obtain ⟨a,ha,has⟩ := exists_between hrs
  obtain ⟨b,hsb⟩ := exists_gt s.re
  let w := (weyl O i).map (algebraMap O F)
  have hw : w ∈ symplecticGroup (Fin n) F :=
    SymplecticGroup.map_mem (weyl_symplectic O i) _
  let K (t : ℂ) := intertwiningKernel (sectionAt π ω t j) w
  have hi (t : ℂ) (ht : r < t.re) : Integrable (K t) μ :=
    intertwiningMatrix_integrable hl hv hp hω hsq (sub_lt_iff_lt_add.mp ht) i j
  have he (y : Sym2 (Fin n) → F) :
      ∃ (c : ℂ) (q : ℝ), 0 < q ∧ ∀ t : ℂ, K t y = c * (q : ℂ)^t :=
    orbit_section_power hp ht hω j (mul_mem (long_bigCell_mem ((symEntryEquiv n F).symm y)) hw)
  have hb : Integrable (fun y => ‖K a y‖ + ‖K b y‖) μ :=
    (hi a (by simpa only [Complex.ofReal_re] using ha)).norm.add
      (hi b (by simpa only [Complex.ofReal_re] using hrs.trans hsb)).norm
  have hs : ∀ᶠ t : ℂ in 𝓝 s, t.re ∈ Set.Ioo a b :=
    Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds has hsb)
  refine continuousAt_of_dominated (F := K) ?_ ?_ hb ?_
  · exact hs.mono fun t h => (hi t (ha.trans h.1)).aestronglyMeasurable
  · filter_upwards [hs] with t h
    refine Eventually.of_forall fun y => ?_
    obtain ⟨c,q,hq,hK⟩ := he y
    rw [hK, hK, hK]
    exact orbit_strip_bound c hq h.1.le h.2.le
  · refine Eventually.of_forall fun y => ?_
    obtain ⟨c,q,hq,hK⟩ := he y
    simp_rw [hK]
    exact continuousAt_const.mul (continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr hq.ne'))

end RamifiedSiegelSeries.Local

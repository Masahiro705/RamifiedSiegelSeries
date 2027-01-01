module

public import RamifiedSiegelSeries.GlobalSharpCusp
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Normal convergence on compact sets of Siegel space and vertical strips -/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Metric
open scoped MatrixOrder
variable {n : ℕ}

private abbrev Form (n : ℕ) := Matrix (Choice n) (Choice n) ℝ

private def form (z : SiegelPoint n) : Form n := z.Y.det • metric z.lift

private theorem form_pos (z : SiegelPoint n) : (form z).PosDef :=
  (metric_pos z.lift).smul z.pos.det_pos

private theorem height_form (z : SiegelPoint n) (c : Coset n) :
    height (form z) (plucker c.out) =
      (n.factorial:ℝ) * z.matrixDenominator (CoprimePair.cosetEquiv c) ^ 2 := by
  have h : height (form z) (plucker c.out) =
      z.Y.det * height (metric z.lift) (plucker c.out) := by
    rw [height,form,smul_mulVec,dotProduct_smul,smul_eq_mul]
    rfl
  rw [h,metric_height,matrixDenominator_coset]
  change _ * (_ * volSq c.out z.lift) = _
  rw [volSq_formula]
  have := z.pos.det_pos
  field_simp

open scoped Matrix.Norms.L2Operator in
private theorem compact_forms (K : Set (SiegelPoint n)) (hK : IsCompact (Z '' K)) :
    IsCompact (form '' K) := by
  let : TopologicalSpace (SiegelPoint n) := TopologicalSpace.induced Z inferInstance
  have hz : Continuous (Z (n := n)) := continuous_induced_dom
  have hx : Continuous (fun z : SiegelPoint n => z.X.val) := by
    convert hz.matrix_map Complex.continuous_re using 1
    ext z i j
    simp [Z]
  have hy : Continuous (fun z : SiegelPoint n => z.Y) := by
    convert hz.matrix_map Complex.continuous_im using 1
    ext z i j
    simp [Z]
  have ht : Continuous (T (n := n)) :=
    ContinuousOn.comp_continuous (CFC.continuousOn_sqrt (A := Matrix (Fin n) (Fin n) ℝ)) hy
      (fun z => z.pos.posSemidef.nonneg)
  have hi : Continuous (fun z : SiegelPoint n => z.T⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    refine (continuousAt_matrix_inv z.T ?_).comp (ht.continuousAt (x := z))
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; simp]
    exact continuousAt_inv₀ z.T_det.ne_zero
  have hl : Continuous (fun z : SiegelPoint n => z.lift.val) :=
    ht.matrix_fromBlocks (hx.matrix_mul hi) continuous_const hi
  have hu : Continuous (fun z : SiegelPoint n => tensor z.lift.val) := by
    apply continuous_matrix
    intro i j
    exact continuous_finsetProd Finset.univ fun k _ => hl.matrix_elem (i k) (j k)
  exact ((Topology.IsInducing.induced Z).isCompact_iff.mpr hK).image
    (hy.matrix_det.smul (hu.matrix_mul hu.matrix_transpose))


private theorem majorant_at (hn : 0 < n) {K : Set (SiegelPoint n)} (hK : IsCompact (Z '' K))
    (z₀ : SiegelPoint n) (h₀ : z₀ ∈ K) {a : ℝ} (ha : (n:ℝ) + 1 < a) :
    ∃ f : CoprimePair.Classes n → ℝ, Summable f ∧
      ∀ z ∈ K, ∀ p, z.matrixDenominator p ^ (-a) ≤ f p := by
  obtain ⟨c,hc,hb⟩ := compare_metrics (compact_forms K hK) ⟨_,z₀,h₀,rfl⟩
    (by rintro _ ⟨z,_,rfl⟩; exact form_pos z) (form_pos z₀) (-a/2)
  refine ⟨_,((z₀.sharp_matrix_real_iff hn a).mpr ha).mul_left c,fun z hz p => ?_⟩
  obtain ⟨d,rfl⟩ := CoprimePair.cosetEquiv.surjective p
  have hi := hb (form z) ⟨z,hz,rfl⟩ _ (plucker_ne_zero d.out)
  have he (u : SiegelPoint n) :
      height (form u) (plucker d.out) ^ (-a/2) =
        (n.factorial:ℝ) ^ (-a/2) * u.matrixDenominator (CoprimePair.cosetEquiv d) ^ (-a) := by
    rw [height_form,Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _),
      ← Real.rpow_natCast_mul (u.matrixDenominator_pos _).le]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he,he,mul_left_comm c] at hi
  exact le_of_mul_le_mul_left hi (by positivity)

/-- One summable bound for all Z in a compact set and all parameters in a
closed vertical strip. The imaginary part of the parameter is unrestricted. -/
theorem normal_matrix (hn : 0 < n) {K : Set (SiegelPoint n)} (hK : IsCompact (Z '' K))
    {a b : ℝ} (ha : (n:ℝ)+1 < a) (hab : a ≤ b) :
    ∃ f : CoprimePair.Classes n → ℝ, Summable f ∧
      ∀ z ∈ K, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ p, ‖z.matrixTerm s p‖ ≤ f p := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀,h₀⟩
  · exact ⟨0,summable_zero,by simp⟩
  obtain ⟨f,hf,hfa⟩ := majorant_at hn hK z₀ h₀ ha
  obtain ⟨g,hg,hgb⟩ := majorant_at hn hK z₀ h₀ (ha.trans_le hab)
  refine ⟨_,hf.add hg,fun z hz s ha' hb' p => ?_⟩
  rw [norm_matrixTerm]
  have hp := z.matrixDenominator_pos p
  refine le_trans ?_ (add_le_add (hfa z hz p) (hgb z hz p))
  rcases le_total 1 (z.matrixDenominator p) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg ha'))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge hp h (neg_le_neg hb'))

end RamifiedSiegelSeries.Spherical.SiegelPoint

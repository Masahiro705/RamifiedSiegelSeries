module

public import RamifiedSiegelSeries.HaarDeterminant
public import RamifiedSiegelSeries.LongLevel
public import RamifiedSiegelSeries.StandardOperator
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The transformed character under standard intertwining

For the lower diagonal block convention the inducing character becomes
`x ↦ χ(x⁻¹) |x|^(-(n+1))`. The right character is unchanged.
All changes of variables are invertible. The covariance statements thus
hold for the total Bochner integral, while the functional equation uses
the separate absolute-convergence results.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open Matrix MeasureTheory

variable {n c : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {m : F → ℝ} {χ χ' : F → ℂ} {f : Block n F → ℂ}

theorem parabolic_levi_upper {A B D : Matrix (Fin n) (Fin n) F}
    (h : fromBlocks A B 0 D ∈ symplecticGroup (Fin n) F) :
    ∃ X : Sym n F, fromBlocks A B 0 D = levi D * unipotent X := by
  obtain ⟨_,hB,hD⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  rw [transpose_zero, Matrix.zero_mul, sub_zero] at hD
  have hA : Aᵀ = D⁻¹ := ((long_parabolic_det h).mul_right_cancel
    (hD.trans (nonsing_inv_mul D ((isUnit_iff_isUnit_det _).mp (long_parabolic_det h))).symm))
  have hi : D⁻¹ᵀ * Dᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv D ((isUnit_iff_isUnit_det _).mp (long_parabolic_det h)),
      transpose_one]
  refine ⟨⟨Dᵀ * B, by rw [IsSymm, transpose_mul, transpose_transpose, hB]⟩, ?_⟩
  have hA' : A = D⁻¹ᵀ := by rw [← hA, transpose_transpose]
  simp only [levi, unipotent, fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, ← Matrix.mul_assoc, hi, Matrix.one_mul, hA']

theorem levi_inverse_mul {g : Matrix (Fin n) (Fin n) F} (hg : IsUnit g) :
    levi g⁻¹ * levi g = 1 := by
  have hd := (isUnit_iff_isUnit_det _).mp hg
  simp only [levi, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    nonsing_inv_nonsing_inv _ hd, ← transpose_mul, nonsing_inv_mul _ hd, transpose_one,
    fromBlocks_one]

theorem intertwiningKernel_change (hf : IsSiegelSection π c χ f)
    {g : Matrix (Fin n) (Fin n) F} (hg : IsUnit g)
    (B : Block n F) (y : Sym2 (Fin n) → F) :
    intertwiningKernel f (levi g * B) y =
      χ (g.det)⁻¹ * intertwiningKernel f B (congruenceCoords gᵀ y) := by
  have ht := (isUnit_transpose g).mpr hg
  have hd : (gᵀ)⁻¹.det = (g.det)⁻¹ := by
    rw [← det_transpose g]
    exact eq_inv_of_mul_eq_one_left (det_nonsing_inv_mul_det _
      ((isUnit_iff_isUnit_det _).mp ht))
  unfold intertwiningKernel congruenceCoords
  rw [Equiv.symm_apply_apply, ← bigCell_levi _ ht, transpose_transpose, ← hd,
    ← hf.levi_mul _ (isUnit_nonsing_inv_iff.mpr ht), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, levi_inverse_mul ht, Matrix.one_mul]

variable [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}

theorem intertwiner_unipotent [MeasurableAdd F]
    (μ : Measure (Sym2 (Fin n) → F)) [μ.IsAddLeftInvariant]
    (f : Block n F → ℂ) (X : Sym n F) (B : Block n F) :
    intertwiner μ f (unipotent X * B) = intertwiner μ f B := by
  have he (y : Sym2 (Fin n) → F) : intertwiningKernel f (unipotent X * B) y =
      intertwiningKernel f B (symEntryEquiv n F X + y) := by
    unfold intertwiningKernel
    rw [← Matrix.mul_assoc, bigCell_mul_unipotent _ X ((symEntryEquiv n F).symm
      (symEntryEquiv n F X + y)) (by rw [add_comm]; rfl)]
  unfold intertwiner
  simp_rw [he]
  exact integral_add_left_eq_self _ _

theorem intertwiner_level (hf : RamifiedSection π c χ f)
    {A B C D : Matrix (Fin n) (Fin n) O} (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hd : ∀ i j, π^c ∣ C i j) (X : Block n F) :
    intertwiner μ f (X * (fromBlocks A B C D).map (algebraMap O F)) =
      χ (algebraMap O F D.det) * intertwiner μ f X := by
  simp only [intertwiner, intertwiningKernel, ← Matrix.mul_assoc, hf.2.2 _ _ _ _ hk hd,
    integral_const_mul]

variable [MeasurableAdd₂ F] [MeasurableMul F] [μ.IsAddLeftInvariant] [SigmaFinite μ]
    [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] [Finite (Level π 1)]

theorem intertwiner_levi_field (hf : IsSiegelSection π c χ f) (hp : Irreducible π)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hm : InverseNorm π m) {g : Matrix (Fin n) (Fin n) F} (hg : IsUnit g) (B : Block n F) :
    intertwiner μ f (levi g * B) = χ (g.det)⁻¹ * (m g.det : ℂ)^(n+1) * intertwiner μ f B := by
  unfold intertwiner
  simp_rw [intertwiningKernel_change hf hg]
  rw [integral_const_mul, integral_symmetric_congruence hp hl hv hm ((isUnit_transpose g).mpr hg),
    det_transpose, mul_assoc]

/-- Full parabolic and right level laws of the standard intertwiner. -/
theorem RamifiedSection.intertwiner_section (hf : RamifiedSection π c χ f) (hp : Irreducible π)
    (hc : 0 < c) (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hm : InverseNorm π m) (hdual : ∀ x : F, x ≠ 0 → χ' x = χ x⁻¹ * (m x : ℂ)^(n+1))
    (hu : ∀ a : O, IsUnit a → χ' (algebraMap O F a) = χ (algebraMap O F a)) :
    RamifiedSection π c χ' (intertwiner μ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hd : π ∣ a - 1 := (dvd_pow_self _ hc.ne').trans ha
    have hz := IsLocalRing.isUnit_or_isUnit_of_add_one
      (show a + -(a - 1) = 1 by rw [← sub_eq_add_neg, sub_sub_cancel])
    have ha' := hz.resolve_right (fun h => hp.not_isUnit (isUnit_of_dvd_unit (dvd_neg.mpr hd) h))
    rw [hu _ ha', hf.1 _ ha]
  · intro A B D h X
    obtain ⟨Y,hY⟩ := parabolic_levi_upper h
    have hd := long_parabolic_det h
    rw [hY, Matrix.mul_assoc, intertwiner_levi_field hf.toSiegel hp hl hv hm hd,
      intertwiner_unipotent, hdual _ ((isUnit_iff_isUnit_det _).mp hd).ne_zero]
  · intro A B C D hk hd X
    have hD := (long_level_units hp.not_isUnit hk
      (fun i j => (dvd_pow_self _ hc.ne').trans (hd i j)) 0).2
    rw [intertwiner_level hf hk hd, hu _ hD]

end RamifiedSiegelSeries.Local

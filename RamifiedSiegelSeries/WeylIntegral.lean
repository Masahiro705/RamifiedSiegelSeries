module

public import RamifiedSiegelSeries.MatrixEquation

/-! # Absolute convergence of all entries of the integral matrix

A right translate by an integral symplectic matrix is periodic modulo
π. Its bottom two blocks can be recovered by the integral inverse, so
there is no loss in the shell estimate. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory
variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {χ : F → ℂ} {f : Block n F → ℂ} {K : Block n O}

theorem RamifiedSection.principal_right (hf : RamifiedSection π 1 χ f)
    (hK : K ∈ symplecticGroup (Fin n) O)
    (hr : K.map (residue π 1) = 1) (g : Block n F) :
    f (g * K.map (algebraMap O F)) = f g := by
  have hC (i j : Fin n) : π ^ 1 ∣ K.toBlocks₂₁ i j := by
    rw [← residue_zero_iff]
    exact (congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hr).trans
      (Matrix.one_apply_ne (by simp))
  have hD (i j : Fin n) : π ^ 1 ∣ K.toBlocks₂₂ i j - (1 : Matrix (Fin n) (Fin n) O) i j := by
    rw [← residue_eq_iff]
    have hmap : (1 : Block n O).map (residue π 1) = 1 := map_one (residue π 1).mapMatrix
    have hh := congrArg (fun M => M (Sum.inr i) (Sum.inr j)) (hr.trans hmap.symm)
    simp only [Matrix.map_apply, Matrix.one_apply, Sum.inr.injEq] at hh
    rw [Matrix.one_apply]
    exact hh
  have hh := hf.2.2 _ _ _ _ (show fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁
    K.toBlocks₂₂ ∈ symplecticGroup (Fin n) O by rwa [fromBlocks_toBlocks]) hC g
  rwa [fromBlocks_toBlocks, hf.1 _ (det_principal hD), one_mul] at hh

theorem RamifiedSection.kernel_period_integral (hf : RamifiedSection π 1 χ f)
    (hK : K ∈ symplecticGroup (Fin n) O) (X Y : Sym n F) (T : Sym n O)
    (he : X.val = Y.val + algebraMap O F π • (integralSym F T).val) :
    f (bigCell X * K.map (algebraMap O F)) = f (bigCell Y * K.map (algebraMap O F)) := by
  let A : Sym n O := ⟨π • T.val,T.property.smul _⟩
  let U : Block n O := fromBlocks 1 A.val 0 1
  have hu : U.map (residue π 1) = 1 := by
    have hz : A.val.map (residue π 1) = 0 := by
      ext i j
      rw [Matrix.map_apply, Matrix.zero_apply, residue_zero_iff, pow_one]
      exact dvd_mul_right _ _
    simp [U, fromBlocks_map, hz, fromBlocks_one]
  have hd : K⁻¹ * U * K ∈ symplecticGroup (Fin n) O :=
    mul_mem (mul_mem (long_inv_mem hK) (upper_symplectic A)) hK
  have hk := SymplecticGroup.symplectic_det hK
  have hr : (K⁻¹ * U * K).map (residue π 1) = 1 := by
    rw [Matrix.map_mul, Matrix.map_mul, hu, Matrix.mul_one, ← Matrix.map_mul,
      nonsing_inv_mul K hk, Matrix.map_one _ (map_zero _) (map_one _)]
  have hu' : U.map (algebraMap O F) = unipotent (integralSym F A) := by
    simp [U, fromBlocks_map, unipotent, integralSym]
  have he' : X.val = Y.val + (integralSym F A).val := by
    rw [he]
    exact congrArg (Y.val + ·) (map_smul_algebra π T.val).symm
  have H := hf.principal_right hd hr (bigCell Y * K.map (algebraMap O F))
  rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv K hk, Matrix.one_mul, Matrix.map_mul, hu', ← Matrix.mul_assoc,
    bigCell_mul_unipotent _ _ _ he'] at H
  exact H

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] {t : Fin (n+1)}

theorem StandardSection.shell_integral (hf : StandardSection π χ t f)
    (hp : Irreducible π) (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ)
    (hK : K ∈ symplecticGroup (Fin n) O) :
    ShellBound π (intertwiningKernel f (K.map (algebraMap O F))) := by
  refine ⟨1, ‖χ (algebraMap O F π)‖⁻¹, zero_le_one, inv_nonneg.mpr (norm_nonneg _),
    hr.geometric, fun r y _ hy => ?_⟩
  let ι := algebraMap O F
  let Y := (symEntryEquiv n F).symm y
  let G := bigCell Y * K.map ι
  change ‖f G‖ ≤ _
  by_cases hz : f G = 0
  · rw [hz, norm_zero]
    positivity
  obtain ⟨D,B,E,hB,hE,hn⟩ := hf.bottom hm hz
  let L := K⁻¹
  have he : G * L.map ι = bigCell Y := by
    rw [show G = _ from rfl, Matrix.mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv K (SymplecticGroup.symplectic_det hK), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_one]
  have he' : fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂ *
      (fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂).map ι =
      bigCell Y := by rw [fromBlocks_toBlocks,fromBlocks_toBlocks]; exact he
  rw [fromBlocks_map, fromBlocks_multiply, hB, hE] at he'
  have hh := congrArg (fun g => (g.toBlocks₂₁, g.toBlocks₂₂)) he'
  have ha (M N : Matrix (Fin n) (Fin n) O) : (M+N).map ι = M.map ι + N.map ι :=
    map_add ι.mapMatrix _ _
  simp only [bigCell, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_assoc,
    ← Matrix.mul_add, Prod.mk.injEq] at hh
  obtain ⟨k,hk,u,hu⟩ := denominator_det (d := 0) hp hy D
    (B*L.toBlocks₁₁+E*L.toBlocks₂₁) (B*L.toBlocks₁₂+E*L.toBlocks₂₂)
    (by rw [pow_zero,one_smul,ha,Matrix.map_mul,Matrix.map_mul]; exact hh.1)
    (by rw [pow_zero,one_smul,ha,Matrix.map_mul,Matrix.map_mul]; exact hh.2)
  rw [hn]
  simpa using hm.det_bound hf.1.char_one hr.one_le hu hk

theorem StandardSection.integrable_weyl [MeasurableSpace F] [MeasurableAdd F] [MeasurableMul F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hf : StandardSection π χ t f) (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hp : Irreducible π)
    (hm : UnitParameter O χ) (hr : AbsoluteRegion π n χ) (i : Fin (n+1)) :
    Integrable (intertwiningKernel f ((weyl O i).map (algebraMap O F))) μ := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  have hi := IsFractionRing.injective O F
  have hd := denominator_of_dvr F hp
  refine integrable_of_shellBound hi hp.ne_zero hl hv hd ?_
    (hf.shell_integral hp hm hr (weyl_symplectic O i))
  exact (measurable_of_scaled_period hi hp.ne_zero hl hd
    ((map_ne_zero_iff _ hi).mpr hp.ne_zero) (f := fun Y => f (bigCell Y *
      (weyl O i).map (algebraMap O F))) (hf.1.kernel_period_integral
        (weyl_symplectic O i))).aestronglyMeasurable

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.StandardSection
public import RamifiedSiegelSeries.StandardOperator

/-!
# A determinant estimate on each denominator shell

If D B = πᵈ I and D E = πᵈ Y with B and E integral, then adj(B) E =
det(B) Y. Thus v(det B) is at least the denominator exponent of Y.
This is enough for absolute convergence in a right half-plane.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n r d : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}
    {y : Sym2 (Fin n) → F}

theorem map_smul_algebra (a : O) (B : Matrix (Fin n) (Fin n) O) :
    (a • B).map (algebraMap O F) = algebraMap O F a • B.map (algebraMap O F) := by
  ext
  simp [Matrix.smul_apply]

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]

theorem denominator_det (hp : Irreducible π)
    (hy : ∀ s, s < r → y ∉ haarBall F π s n)
    (D : Matrix (Fin n) (Fin n) F) (B E : Matrix (Fin n) (Fin n) O)
    (hB : D * B.map (algebraMap O F) = algebraMap O F π ^ d • (1 : Matrix (Fin n) (Fin n) F))
    (hE : D * E.map (algebraMap O F) = algebraMap O F π ^ d • ((symEntryEquiv n F).symm y).val) :
    ∃ k : ℕ, r ≤ k ∧ ∃ u : Oˣ, D.det * algebraMap O F π ^ k =
      algebraMap O F π ^ (d*n) * algebraMap O F (u : O) := by
  let ι := algebraMap O F
  let Y := ((symEntryEquiv n F).symm y).val
  have hπ : ι π ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hd : D.det * ι B.det = ι π ^ (d*n) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← det_mul, hB, det_smul, det_one,
      mul_one, Fintype.card_fin, pow_mul]
  have hn : D.det * ι B.det ≠ 0 := hd.trans_ne (pow_ne_zero _ hπ)
  have huD : IsUnit D := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn))
  have hnB : B.det ≠ 0 := fun h => right_ne_zero_of_mul hn (by rw [h, map_zero])
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hnB hp
  have hY : B.map ι * Y = E.map ι := by
    apply huD.mul_left_cancel
    rw [← Matrix.mul_assoc, hB, Matrix.smul_mul, Matrix.one_mul]
    exact hE.symm
  have he : (B.adjugate * E).map ι = ι B.det • Y := by
    rw [Matrix.map_mul, ← hY, ← Matrix.mul_assoc, ← Matrix.map_mul, adjugate_mul,
      map_smul_algebra, Matrix.smul_mul]
    change ι B.det • (ι.mapMatrix 1 * Y) = _
    rw [map_one, Matrix.one_mul]
  refine ⟨k, ?_, u, ?_⟩
  · by_contra! hk
    apply hy k hk
    intro ij
    induction ij using Sym2.inductionOn with
    | mk i j =>
      refine ⟨(B.adjugate * E) i j * (u : O), ?_⟩
      have hij := congrArg (fun M => M i j) he
      change ι ((B.adjugate * E) i j) = ι B.det * y s(i,j) at hij
      change ι _ = ι π ^ k * y s(i,j)
      rw [map_mul, hij, ← map_pow, ← hu, map_mul]
      ring
  · change D.det * ι π ^ k = ι π ^ (d*n) * ι (u : O)
    rw [← map_pow, ← hu, map_mul, ← mul_assoc, hd]

omit [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] in
theorem UnitParameter.det_bound (hm : UnitParameter O χ) (h1 : χ 1 = 1)
    (hπ : 1 ≤ ‖χ (algebraMap O F π)‖) {z : F} {m k : ℕ} {u : Oˣ}
    (hz : z * algebraMap O F π ^ k = algebraMap O F π ^ m * algebraMap O F (u : O))
    (hk : r ≤ k) :
    ‖χ z‖ ≤ ‖χ (algebraMap O F π)‖^m * (‖χ (algebraMap O F π)‖⁻¹)^r := by
  have ha := congrArg (fun x => ‖χ x‖) hz
  simp only [hm.1, hm.map_pow h1, norm_mul, Complex.norm_pow, hm.2 _ u.isUnit, mul_one] at ha
  have hp : 0 < ‖χ (algebraMap O F π)‖ := lt_of_lt_of_le zero_lt_one hπ
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hp _)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hπ hk) (norm_nonneg _)).trans ha.le)

omit [IsFractionRing O F] [IsDiscreteValuationRing O] [IsDomain O] in
theorem AbsoluteRegion.one_le [Finite (Level π 1)]
    (h : AbsoluteRegion π n χ) : 1 ≤ ‖χ (algebraMap O F π)‖ := by
  exact le_trans (one_le_pow₀ (show 1 ≤ (Nat.card (Level π 1) : ℝ) by
    exact_mod_cast (show 1 ≤ Nat.card (Level π 1) from Nat.card_pos))) (le_of_lt h)

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.WeylDeterminant

/-! # Triviality of the product character on the Weyl stabilizer -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ}
    {A B D a b c d : Matrix (Fin n) (Fin n) O}

theorem weyl_det_congr (t : Fin (n+1))
    (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O) (hc : ∀ i j, π ∣ c i j)
    (hw : fromBlocks A B 0 D * weyl O t = weyl O t * fromBlocks a b c d) :
    ∃ m : O, π ∣ D.det * d.det - m^2 := by
  let E := diagonal (fun i : Fin n => if i.val + t.val < n then (0:O) else 1)
  let H := 1-E
  have he : E*E = E := by
    unfold E
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split <;> simp
  have he' : Eᵀ = E := diagonal_transpose _
  have hh' : Hᵀ = H := by rw [show H = 1-E from rfl, transpose_sub, transpose_one, he']
  have h0 : H * E = 0 := by rw [show H = 1-E from rfl, Matrix.sub_mul, Matrix.one_mul, he, sub_self]
  have hH : H * H = H := by
    change H * (1-E) = H
    rw [Matrix.mul_sub, Matrix.mul_one, h0, sub_zero]
  change fromBlocks A B 0 D * fromBlocks H (-E) E H =
    fromBlocks H (-E) E H * fromBlocks a b c d at hw
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hw
  obtain ⟨_,_,hDE,hDH⟩ := hw
  rw [Matrix.zero_mul, zero_add] at hDE hDH
  let φ := residue π 1
  let ρ : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) (Level π 1) := φ.mapMatrix
  have hz : ρ c = 0 := by
    refine Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr (by rw [pow_one]; exact hc i j)
  have ht (M : Matrix (Fin n) (Fin n) O) : ρ Mᵀ = (ρ M)ᵀ := rfl
  have had := congrArg ρ (SymplecticGroup.fromBlocks_mem_iff.mp hk).2.2
  rw [map_sub, map_mul, map_mul, ht, ht, hz, transpose_zero, Matrix.zero_mul, sub_zero,
    map_one] at had
  have had' : ρ a * (ρ d)ᵀ = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using
      congrArg Matrix.transpose (mul_eq_one_comm.mp had)
  have hu := congrArg ρ hDE
  rw [map_mul, map_add, map_mul, map_mul, hz, Matrix.mul_zero, add_zero] at hu
  have hv := congrArg ρ hDH
  rw [map_mul, map_add, map_mul, map_mul] at hv
  have ht1 : ρ E + ρ H = 1 := by rw [← map_add, show E+H = 1 from add_sub_cancel _ _, map_one]
  have hD : ρ H * ρ D = ρ H * ρ d := by
    have h0' : ρ H * ρ E = 0 := by rw [← map_mul, h0, map_zero]
    calc
      _ = ρ H * (ρ D * (ρ E + ρ H)) := by rw [ht1, Matrix.mul_one]
      _ = _ := by rw [Matrix.mul_add, hu, hv, Matrix.mul_add, Matrix.mul_add,
        ← Matrix.mul_assoc, h0', Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, h0',
        Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← map_mul, hH]
  refine ⟨(E+H*d).det, ?_⟩
  have hu' := det_weyl_relation ht1 (by rw [← map_mul, he]) (by rw [← ht, he'])
    (by rw [← ht, hh']) had' hu hD
  have eq : φ (D.det * d.det) = φ ((E+H*d).det ^ 2) := by
    rw [map_mul, map_pow, RingHom.map_det, RingHom.map_det, RingHom.map_det, map_add, map_mul]
    exact hu'
  simpa only [pow_one] using (residue_eq_iff π 1 _ _).mp eq

variable [IsLocalRing O]

theorem weyl_char_of_square (hnu : ¬IsUnit π) (hm : ∀ x y, χ (x*y) = χ x * χ y)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    {x m : O} (hx : IsUnit x) (he : π ∣ x - m^2) :
    χ (algebraMap O F x) = 1 := by
  obtain ⟨u,rfl⟩ := hx
  have hh : π ∣ m^2 * ↑u⁻¹ - 1 := by
    simpa only [sub_mul, u.mul_inv] using (dvd_sub_comm.mp he).mul_right (↑u⁻¹ : O)
  have h1 : IsUnit (m^2 * ↑u⁻¹) :=
    (IsLocalRing.isUnit_or_isUnit_of_add_one
      (show m^2 * ↑u⁻¹ + -(m^2 * ↑u⁻¹ - 1) = 1 by rw [← sub_eq_add_neg, sub_sub_cancel])).resolve_right
      (fun hu => hnu (isUnit_of_dvd_unit (dvd_neg.mpr hh) hu))
  have hu : IsUnit m := isUnit_of_dvd_unit ((dvd_pow_self m (by decide : 2 ≠ 0)).mul_right _) h1
  have hh' := hn _ hh
  rw [map_mul, map_pow, sq, hm, hm, ← sq, hq _ hu, one_mul] at hh'
  calc
    _ = χ (algebraMap O F (↑u⁻¹ : O)) * χ (algebraMap O F (↑u : O)) := by rw [hh', one_mul]
    _ = 1 := by rw [← hm, ← map_mul, u.inv_mul]; exact hn _ (by simp)

theorem weyl_stabilizer (hnu : ¬IsUnit π) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (t : Fin (n+1)) (hp : fromBlocks A B 0 D ∈ symplecticGroup (Fin n) O)
    (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O) (hc : ∀ i j, π ∣ c i j)
    (hw : weyl O t = fromBlocks A B 0 D * weyl O t * fromBlocks a b c d) :
    χ (algebraMap O F D.det) * χ (algebraMap O F d.det) = 1 := by
  have hk' := long_inv_mem hk
  rw [long_block_inv hk] at hk'
  have he := congrArg (fun M => M * (fromBlocks a b c d)⁻¹) hw
  rw [Matrix.mul_assoc _ (fromBlocks a b c d), mul_nonsing_inv _ (SymplecticGroup.symplectic_det hk),
    Matrix.mul_one, long_block_inv hk] at he
  have hc' (i j : Fin n) : π ∣ (-cᵀ) i j := dvd_neg.mpr (hc j i)
  obtain ⟨m,hM⟩ := weyl_det_congr t hk' hc' he.symm
  have hu := ((isUnit_iff_isUnit_det _).mp (long_parabolic_det hp)).mul
    (long_level_units hnu hk' hc' 0).2
  have h := weyl_char_of_square hnu hm.1 hn hq hu hM
  have ha := long_level_character hnu hm hn hq hk hc 0
  rw [Matrix.zero_mul, add_zero] at ha
  rwa [map_mul, hm.1, det_transpose, ha] at h

end RamifiedSiegelSeries.Local

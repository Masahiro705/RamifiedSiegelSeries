module

public import RamifiedSiegelSeries.WeylStabilizer

/-! # Transport by the Siegel parabolic and the integral level subgroup

A transport relates a matrix x to p x k and records just the factor
χ(det Dₚ) χ(det Dₖ). Multiplication on the right is only multiplicative
on the lower right determinant after reduction modulo π.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {x y w : Block n F} {z z' : ℂ}

def Transports (π : O) (χ : F → ℂ) (y x : Block n F) (z : ℂ) : Prop :=
  ∃ (P Q D : Matrix (Fin n) (Fin n) F) (a b c d : Matrix (Fin n) (Fin n) O),
    fromBlocks P Q 0 D ∈ symplecticGroup (Fin n) F ∧
    fromBlocks a b c d ∈ symplecticGroup (Fin n) O ∧
    (∀ i j, π ∣ c i j) ∧
    y = fromBlocks P Q 0 D * x * (fromBlocks a b c d).map (algebraMap O F) ∧
    z = χ D.det * χ (algebraMap O F d.det)

theorem char_unit_congr (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    {x y : O} (hy : IsUnit y) (hd : π ∣ x-y) :
    χ (algebraMap O F x) = χ (algebraMap O F y) := by
  obtain ⟨u,rfl⟩ := hy
  have ht : π ∣ x * ↑u⁻¹ - 1 := by
    simpa only [sub_mul, u.mul_inv] using hd.mul_right (↑u⁻¹ : O)
  calc
    _ = χ (algebraMap O F (x*↑u⁻¹ * (u : O))) := by rw [mul_assoc, u.inv_mul, mul_one]
    _ = _ := by rw [map_mul, hm.1, hn _ ht, one_mul]

namespace Transports

theorem left (π : O) (h1 : χ 1 = 1) {P Q D : Matrix (Fin n) (Fin n) F}
    (hp : fromBlocks P Q 0 D ∈ symplecticGroup (Fin n) F) (x : Block n F) :
    Transports π χ (fromBlocks P Q 0 D * x) x (χ D.det) := by
  refine ⟨P,Q,D,1,0,0,1,hp,?_,fun i j => by simp,?_,?_⟩
  · rw [fromBlocks_one]
    exact one_mem _
  · rw [fromBlocks_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  · rw [det_one, map_one, h1, mul_one]

theorem right (h1 : χ 1 = 1) {a b c d : Matrix (Fin n) (Fin n) O}
    (hk : fromBlocks a b c d ∈ symplecticGroup (Fin n) O) (hc : ∀ i j, π ∣ c i j)
    (x : Block n F) :
    Transports π χ (x * (fromBlocks a b c d).map (algebraMap O F)) x
      (χ (algebraMap O F d.det)) := by
  refine ⟨1,0,1,a,b,c,d,?_,hk,hc,?_,?_⟩
  · rw [fromBlocks_one]
    exact one_mem _
  · rw [fromBlocks_one, Matrix.one_mul]
  · rw [det_one, h1, one_mul]

theorem refl (π : O) (h1 : χ 1 = 1) (x : Block n F) : Transports π χ x x 1 := by
  have h := left π h1 (P := 1) (Q := 0) (D := 1)
    (by rw [fromBlocks_one]; exact one_mem _) x
  rwa [fromBlocks_one, Matrix.one_mul, det_one, h1] at h

theorem reverse (h : Transports π χ y x z) : ∃ r, Transports π χ x y r := by
  obtain ⟨P,Q,D,a,b,c,d,hp,hk,hc,rfl,_⟩ := h
  have hp' := long_inv_mem hp
  have hk' := long_inv_mem hk
  have he := long_block_inv hp
  rw [transpose_zero, neg_zero] at he
  rw [he] at hp'
  rw [long_block_inv hk] at hk'
  refine ⟨_,_,_,_,_,_,_,_,hp',hk',fun i j => dvd_neg.mpr (hc j i),?_,rfl⟩
  rw [← he, ← long_block_inv hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det hp), Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ (SymplecticGroup.symplectic_det hk),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

variable [IsLocalRing O]

theorem trans (h : Transports π χ w y z) (h' : Transports π χ y x z')
    (hnu : ¬ IsUnit π) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1) :
    Transports π χ w x (z*z') := by
  obtain ⟨P,Q,D,a,b,c,d,hp,hk,hc,rfl,rfl⟩ := h
  obtain ⟨P',Q',D',a',b',c',d',hp',hk',hc',rfl,rfl⟩ := h'
  have hp'' := mul_mem hp hp'
  have hk'' := mul_mem hk' hk
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at hp''
  rw [fromBlocks_multiply] at hk''
  refine ⟨_,_,_,_,_,_,_,hp'',hk'',?_,?_,?_⟩
  · intro i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => (hc' i k).mul_right _)
      (Finset.dvd_sum fun k _ => (hc k j).mul_left _)
  · rw [← fromBlocks_multiply, Matrix.map_mul]
    have he : fromBlocks P Q 0 D * fromBlocks P' Q' 0 D' =
        fromBlocks (P*P') (P*Q'+Q*D') 0 (D*D') := by
      simp [fromBlocks_multiply]
    rw [he.symm]
    simp only [Matrix.mul_assoc]
  · have hd := (long_level_units hnu hk hc 0).2
    have hd' := (long_level_units hnu hk' hc' 0).2
    have hc0 : (residue π 1).mapMatrix c' = 0 := by
      exact Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr (by rw [pow_one]; exact hc' i j)
    have hu : π ∣ (c' * b + d' * d).det - d'.det * d.det := by
      have hr : residue π 1 (c' * b + d' * d).det = residue π 1 (d'.det*d.det) := by
        rw [← det_mul, RingHom.map_det, RingHom.map_det, map_add, map_mul, hc0,
          Matrix.zero_mul, zero_add]
      simpa only [pow_one] using (residue_eq_iff π 1 _ _).mp hr
    rw [char_unit_congr hm hn (hd'.mul hd) hu, map_mul, det_mul, hm.1, hm.1]
    ring

end Transports
end RamifiedSiegelSeries.Local

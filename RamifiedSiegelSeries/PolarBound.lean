module

public import RamifiedSiegelSeries.FiniteSum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integral bounds for the inverse polar matrix

The column condition over a ring is first turned into a single matrix
identity. It descends to every quotient. An adjugate gives a sufficient
determinant bound, whereas diagonal reduction gives the exact individual
divisibility conditions. Over an integral domain one can also test the
scaled inverse in any field containing the domain.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Each coordinate vector multiplied by `π^h` belongs to the image of
the polar matrix. This makes sense also after reduction modulo a power of π. -/
def PolarBound (π : R) (h : ℕ) (C : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i : Fin n, ∃ v : Fin n → R, (C+Cᵀ) *ᵥ v = π^h • Pi.single i 1

namespace PolarBound

variable {π : R} {h : ℕ} {C : Matrix (Fin n) (Fin n) R}

theorem iff_matrix : PolarBound π h C ↔
    ∃ X : Matrix (Fin n) (Fin n) R, (C+Cᵀ)*X = π^h • (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro hb
    choose v hv using hb
    refine ⟨Matrix.of fun i j => v j i, Matrix.ext_of_mulVec_single fun j => ?_⟩
    rw [← mulVec_mulVec, mulVec_single_one, smul_mulVec, one_mulVec]
    exact hv j
  · rintro ⟨X, hX⟩ i
    refine ⟨X *ᵥ Pi.single i 1, ?_⟩
    rw [mulVec_mulVec, hX, smul_mulVec, one_mulVec]

/-- Adjugate bound. Neither a domain nor a nonvanishing determinant is needed. -/
theorem of_det_dvd (hd : (C+Cᵀ).det ∣ π^h) : PolarBound π h C := by
  obtain ⟨a, ha⟩ := hd
  refine iff_matrix.mpr ⟨a • (C+Cᵀ).adjugate, ?_⟩
  rw [Matrix.mul_smul, mul_adjugate, smul_smul, mul_comm, ← ha]

/-- Increasing a bound multiplies a solution by the extra power of π. -/
theorem mono (hb : PolarBound π h C) {k : ℕ} (hk : h ≤ k) : PolarBound π k C := by
  obtain ⟨X, hX⟩ := iff_matrix.mp hb
  refine iff_matrix.mpr ⟨π^(k-h) • X, ?_⟩
  rw [Matrix.mul_smul, hX, smul_smul, ← pow_add, Nat.sub_add_cancel hk]

private theorem map_identity {S : Type*} [CommRing S] (f : R →+* S) (a : R) :
    (a • (1 : Matrix (Fin n) (Fin n) R)).map f = f a • 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply]
  split <;> simp

/-- In particular, take f to be a quotient homomorphism. -/
theorem map {S : Type*} [CommRing S] (hb : PolarBound π h C) (f : R →+* S) :
    PolarBound (f π) h (C.map f) := by
  obtain ⟨X, hX⟩ := iff_matrix.mp hb
  refine iff_matrix.mpr ⟨X.map f, ?_⟩
  rw [← transpose_map, ← Matrix.map_add f (map_add f), ← Matrix.map_mul, hX,
    map_identity, map_pow]

/-- Exact elementary-divisor criterion, given any diagonalization by
invertible row and column operations. No divisibility order is required. -/
theorem iff_diagonal {U V : Matrix (Fin n) (Fin n) R} {d : Fin n → R}
    (hu : IsUnit U) (hv : IsUnit V) (hd : U*(C+Cᵀ)*V = diagonal d) :
    PolarBound π h C ↔ ∀ i, d i ∣ π^h := by
  rw [iff_matrix]
  constructor
  · rintro ⟨X, hX⟩ i
    have hu' := (Matrix.isUnit_iff_isUnit_det U).mp hu
    have hv' := (Matrix.isUnit_iff_isUnit_det V).mp hv
    have he : diagonal d * (V⁻¹ * X * U⁻¹) = π^h • (1 : Matrix (Fin n) (Fin n) R) := by
      rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, V.mul_nonsing_inv_cancel_right _ hv',
        Matrix.mul_assoc U, hX, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, U.mul_nonsing_inv hu']
    refine ⟨(V⁻¹ * X * U⁻¹) i i, ?_⟩
    have hii := congrArg (fun A : Matrix (Fin n) (Fin n) R => A i i) he
    simpa only [diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
      using hii.symm
  · intro hb
    choose e he using hb
    have hd' : diagonal d * diagonal e = π^h • (1 : Matrix (Fin n) (Fin n) R) := by
      rw [diagonal_mul_diagonal]
      ext i j
      simp [diagonal_apply, ← he, Matrix.one_apply, mul_ite]
    refine ⟨V * diagonal e * U, hu.mul_left_cancel ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, hd',
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]

/-- For a chain of elementary divisors it suffices to test the largest. -/
theorem iff_largest {U V : Matrix (Fin n) (Fin n) R} {d : Fin n → R}
    (hu : IsUnit U) (hv : IsUnit V) (hd : U*(C+Cᵀ)*V = diagonal d)
    (j : Fin n) (hl : ∀ i, d i ∣ d j) : PolarBound π h C ↔ d j ∣ π^h := by
  rw [iff_diagonal hu hv hd]
  exact ⟨fun hb => hb j, fun hj i => dvd_trans (hl i) hj⟩

/-- Exact adjugate criterion when the determinant is regular. -/
theorem iff_adjugate [IsDomain R] (hd : (C+Cᵀ).det ≠ 0) :
    PolarBound π h C ↔ ∀ i j, (C+Cᵀ).det ∣ π^h * (C+Cᵀ).adjugate i j := by
  rw [iff_matrix]
  constructor
  · rintro ⟨X, hX⟩ i j
    have he := congrArg (fun A => (C+Cᵀ).adjugate * A) hX
    change (C+Cᵀ).adjugate * ((C+Cᵀ)*X) =
      (C+Cᵀ).adjugate * (π^h • (1 : Matrix (Fin n) (Fin n) R)) at he
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at he
    refine ⟨X i j, ?_⟩
    exact congrArg (fun A : Matrix (Fin n) (Fin n) R => A i j) he.symm
  · intro hb
    choose x hx using hb
    let X := Matrix.of x
    have he : (C+Cᵀ).det • X = π^h • (C+Cᵀ).adjugate := by
      ext i j
      exact (hx i j).symm
    have hm : (C+Cᵀ).det • ((C+Cᵀ)*X) =
        (C+Cᵀ).det • (π^h • (1 : Matrix (Fin n) (Fin n) R)) := by
      rw [← Matrix.mul_smul, he, Matrix.mul_smul, mul_adjugate, smul_comm]
    refine ⟨X, ?_⟩
    ext i j
    exact mul_left_cancel₀ hd (congrArg (fun A : Matrix (Fin n) (Fin n) R => A i j) hm)

/-- Clear the denominators of the inverse in any extension ring in which
the polar matrix is a unit, and descend the identity by injectivity. -/
theorem iff_scaled_inverse {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (hd : IsUnit ((C+Cᵀ).map f).det) :
    PolarBound π h C ↔ ∃ X : Matrix (Fin n) (Fin n) R,
      X.map f = (f π)^h • ((C+Cᵀ).map f)⁻¹ := by
  rw [iff_matrix]
  have hm (X : Matrix (Fin n) (Fin n) R) :
      (C+Cᵀ)*X = π^h • (1 : Matrix (Fin n) (Fin n) R) ↔
        (C+Cᵀ).map f * X.map f = (f π)^h • (1 : Matrix (Fin n) (Fin n) S) := by
    rw [← Matrix.map_mul, ← map_pow, ← map_identity]
    exact (Matrix.map_injective hf).eq_iff.symm
  refine exists_congr fun X => ?_
  rw [hm]
  constructor
  · intro he
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (X.map f) hd, he,
      Matrix.mul_smul, Matrix.mul_one]
  · intro he
    rw [he, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hd]

/-- In a fraction field, the exact condition is integrality of every
entry of `π^h H⁻¹`, with H the polar matrix. -/
theorem iff_integral_inverse {K : Type*} [Field K] (f : R →+* K)
    (hf : Function.Injective f) (hd : (C+Cᵀ).det ≠ 0) :
    PolarBound π h C ↔ ∀ i j, (f π)^h * ((C+Cᵀ).map f)⁻¹ i j ∈ Set.range f := by
  have hu : IsUnit ((C+Cᵀ).map f).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff f hf).mpr hd
  rw [iff_scaled_inverse f hf hu]
  constructor
  · rintro ⟨X, he⟩ i j
    refine ⟨X i j, ?_⟩
    exact congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j) he
  · intro hb
    choose x hx using hb
    refine ⟨Matrix.of x, ?_⟩
    ext i j
    exact hx i j

end PolarBound
end RamifiedSiegelSeries.Local

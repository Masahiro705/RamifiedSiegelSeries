module

public import RamifiedSiegelSeries.FrickeOperator
public import RamifiedSiegelSeries.IntegralComparison
public import RamifiedSiegelSeries.WeylRankOne

/-! # Reflection from the first row to the last

For a supported index the exponent n−j is even. The two character
values on the uniformizer cancel, leaving an integral power of q and
a nonnegative power of the variable z = q^(-s).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
    {ω : F → ℂ} {n : ℕ}

private theorem centered_inverse_even (hp : Irreducible π)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (s : ℂ) {r : ℕ} (hr : r % 2 = 0) :
    centered π ω n s ((algebraMap O F π)⁻¹)^r =
      (spectralVar π s)^r / (Nat.card (Level π 1) : ℂ)^((n+1)*r/2) := by
  have hπ := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hm := inverseNorm_spec F hp
  have hχ : TameQuadratic π (centered π ω n s) := hω.inducing_tame hp hm n s
  have hi : centered π ω n s ((algebraMap O F π)⁻¹) =
      (centered π ω n s (algebraMap O F π))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hχ.1,inv_mul_cancel₀ hπ,hχ.one])
  let q : ℂ := Nat.card (Level π 1)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he : centered π ω n s ((algebraMap O F π)⁻¹)^2 =
      (spectralVar π s)^2 / q^(n+1) := by
    rw [hi, inv_pow, centered, inducing, ite_eq_right hπ, mul_pow, hsq _ hπ, one_mul, hm.2.2,
      Complex.ofReal_natCast, spectralVar, Complex.cpow_neg, inv_pow]
    change ((q^(s + ((n:ℂ)+1)/2))^2)⁻¹ = ((q^s)^2)⁻¹ / q^(n+1)
    rw [Complex.cpow_add _ _ hq, mul_pow, sq (q ^ (((n:ℂ)+1)/2)),
      ← Complex.cpow_add _ _ hq, add_halves, ← Complex.cpow_natCast q (n+1),
      Nat.cast_add, Nat.cast_one, mul_inv, div_eq_mul_inv]
  obtain ⟨k, hk⟩ : ∃ k, r = 2*k := ⟨r/2,by omega⟩
  rw [hk, show (n+1)*(2*k)/2 = (n+1)*k by
    rw [show (n+1)*(2*k) = (n+1)*k*2 by ring, Nat.mul_div_cancel _ (by decide : 0<2)],
    pow_mul, he, div_pow, ← pow_mul, ← pow_mul]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem intertwiningMatrix_fricke
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1) (s : ℂ) (j : Fin (n+1)) :
    intertwiningMatrix π μ ω s 0 j =
      ω (-1)^j.val * (Nat.card (Level π 1) : ℂ)^(n*(n+1)/2) *
        (spectralVar π s)^(n-j.val) / (Nat.card (Level π 1) : ℂ)^((n+1)*(n-j.val)/2) *
          intertwiningMatrix π μ ω s (Fin.last n) j.rev := by
  by_cases hr : (n-j.val)%2 = 0
  · have hπ := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
    have hχ : TameQuadratic π (centered π ω n s) :=
      hω.inducing_tame hp (inverseNorm_spec F hp) n s
    have he := intertwiningMatrix_fricke_all hl hv hp ht hω hsq s 0 j
    rw [Fin.val_zero, pow_zero, one_mul, Fin.rev_zero, ← neg_one_mul, hχ.1,
      centered_neg_one hp, mul_pow, show centered π ω n s ((algebraMap O F π)⁻¹)^n =
        centered π ω n s ((algebraMap O F π)⁻¹)^j.val *
        centered π ω n s ((algebraMap O F π)⁻¹)^(n-j.val) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)],
      centered_inverse_even hp hω hsq s hr] at he
    have hε : ω (-1)^j.val * ω (-1)^j.val = 1 := by
      rw [← mul_pow, ← sq, hsq _ (neg_ne_zero.mpr one_ne_zero), one_pow]
    apply mul_left_cancel₀ (pow_ne_zero j.val (hχ.nonzero (inv_ne_zero hπ)))
    calc
      _ = ω (-1)^j.val * (ω (-1)^j.val *
            centered π ω n s ((algebraMap O F π)⁻¹)^j.val * intertwiningMatrix π μ ω s 0 j) := by
        rw [← mul_assoc, ← mul_assoc, hε, one_mul]
      _ = _ := by rw [he]; ring
  · have hj : j.rev.val = n-j.val := by rw [Fin.val_rev]; omega
    rw [intertwiningMatrix_support hl hv hp hω s 0 j (by simp; omega),
      intertwiningMatrix_support hl hv hp hω s (Fin.last n) j.rev (by rw [Fin.val_last, hj]; omega),
      mul_zero]

end RamifiedSiegelSeries.Local

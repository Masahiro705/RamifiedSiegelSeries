module

public import RamifiedSiegelSeries.SiegelEquation
public import RamifiedSiegelSeries.WeylParity

/-!
# A polynomial test for the hypergeometric entry formula

The local functional equation has already been proved independently.
These results isolate the additional comparison with the terminating
series. Use the corner (0,n) to remove the common scalar, then reverse
the polynomial core and substitute X², since u = X⁻².
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Polynomial MeasureTheory

variable {n : ℕ} {q : ℝ} {u β z : ℂ}

theorem rawMatrix_edge (hq : 1 < q) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (β : ℂ) :
    rawMatrix q u β n 0 (Fin.last n) = 1 := by
  rw [rawMatrix_eq hq hu hr]
  simp [fullM,fullBlock_first,headFactor,cPoch]

def reversedCore (q : ℝ) (β : ℂ) (n : ℕ) (i j : Fin (n+1)) : ℂ[X] :=
  (reflect (n/2) (continuedMatrixPoly q β n i j)).comp (X^2)

theorem reversedCore_eval (hz : z ≠ 0) (q : ℝ) (β : ℂ) (n : ℕ) (i j : Fin (n+1)) :
    (reversedCore q β n i j).eval z =
      (z^2)^(n/2) * continuedCore q (z^2)⁻¹ β n i j := by
  rw [reversedCore,eval_comp,eval_pow,eval_X,
    eval_reflect_mul (pow_ne_zero _ hz) (continuedMatrixPoly_degree q β n i j),
    continuedMatrixPoly_eval]

theorem reversedCore_normalize (hq : 1 < q) (hz : z ≠ 0)
    (hr : Full.Regular q ((z^2)⁻¹*q/(q:ℂ)^n) n) (β : ℂ) :
    (reversedCore q β n 0 (Fin.last n)).eval z ≠ 0 ∧
      ∀ i j, (reversedCore q β n i j).eval z =
        (reversedCore q β n 0 (Fin.last n)).eval z * rawMatrix q (z^2)⁻¹ β n i j := by
  have hu := inv_ne_zero (pow_ne_zero 2 hz)
  have he := rawMatrix_edge hq hu hr β
  rw [rawMatrix_continued hq hu hr,continuedM,Matrix.smul_apply,smul_eq_mul] at he
  refine ⟨?_,fun i j => ?_⟩
  · rw [reversedCore_eval hz]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) (right_ne_zero_of_mul (he.trans_ne one_ne_zero))
  · rw [reversedCore_eval hz,reversedCore_eval hz,rawMatrix_continued hq hu hr,
      continuedM,Matrix.smul_apply,smul_eq_mul,mul_assoc,← mul_assoc (continuedCore _ _ _ _ _ _),
      mul_comm (continuedCore _ _ _ _ 0 _),he,one_mul]

def entryTest (q : ℝ) (β : ℂ) (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]) : Prop :=
  ∀ i j, P i j * reversedCore q β n 0 (Fin.last n) = D * reversedCore q β n i j

theorem entryTest_specialize (hq : 1 < q) (hz : z ≠ 0)
    (hr : Full.Regular q ((z^2)⁻¹*q/(q:ℂ)^n) n)
    {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]} (H : entryTest q β D P)
    (i j : Fin (n+1)) :
    (P i j).eval z = D.eval z * rawMatrix q (z^2)⁻¹ β n i j := by
  obtain ⟨he,h⟩ := reversedCore_normalize hq hz hr β
  apply mul_right_cancel₀ he
  rw [← eval_mul,H,eval_mul,h i j,mul_assoc,mul_comm _ ((reversedCore _ _ _ _ _).eval z)]

def badParameters (q : ℝ) (n : ℕ) : ℂ[X] :=
  ∏ k ∈ Finset.range n, (X^2 - C ((q:ℂ) * (q/(q:ℂ)^n) * ((q:ℂ)^2)^k))

theorem badParameters_ne (hq : 1 < q) (n : ℕ) : badParameters q n ≠ 0 := by
  have h := Full.nz hq
  refine Finset.prod_ne_zero_iff.mpr fun k _ he => ?_
  have e := congrArg (eval (0:ℂ)) he
  simp [h] at e

theorem regular_of_eval (hz : z ≠ 0) (he : (badParameters q n).eval z ≠ 0) :
    Full.Regular q ((z^2)⁻¹*q/(q:ℂ)^n) n := by
  intro k hk h
  rw [badParameters,eval_prod] at he
  apply (Finset.prod_ne_zero_iff.mp he k (Finset.mem_range.mpr hk))
  rw [eval_sub,eval_pow,eval_X,eval_C]
  have hz' := pow_ne_zero 2 hz
  rw [mul_div_assoc,← mul_assoc (q:ℂ),mul_comm (q:ℂ) ((z^2)⁻¹),mul_assoc,mul_assoc] at h
  have H := congrArg ((z^2) * ·) (sub_eq_zero.mp h)
  rw [mul_one, mul_inv_cancel_left₀ hz', ← mul_assoc (q:ℂ)] at H
  exact sub_eq_zero.mpr H

theorem polynomial_eq_of_regular {m : ℕ} (hm : 1 < m) (hq : 1 < q) (n : ℕ)
    {P Q : ℂ[X]} (H : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      Full.Regular q ((((m:ℂ)^(-s))^2)⁻¹*q/(q:ℂ)^n) n →
      P.eval ((m:ℂ)^(-s)) = Q.eval ((m:ℂ)^(-s))) : P = Q := by
  apply mul_right_cancel₀ (badParameters_ne hq n)
  apply polynomial_eq_of_halfplane hm n
  intro s hs
  rw [eval_mul,eval_mul]
  by_cases he : (badParameters q n).eval ((m:ℂ)^(-s)) = 0
  · rw [he,mul_zero,mul_zero]
  have hz : (m:ℂ)^(-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl
    (Nat.cast_ne_zero.mpr (by omega)))
  rw [H s hs (regular_of_eval hz he)]

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}
    {ω : F → ℂ} {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}

/-- Comparing with the terminating series is equivalent to a finite family
of polynomial identities for the actual Hecke numerators. -/
theorem entryTest_iff (hq : 1 < q) (hp : Irreducible π) (hD : D ≠ 0)
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval (spectralVar π s) * intertwiningMatrix π μ ω s i j = (P i j).eval (spectralVar π s)) :
    entryTest q β D P ↔ ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      D.eval (spectralVar π s) ≠ 0 →
      Full.Regular q (((spectralVar π s)^2)⁻¹*q/(q:ℂ)^n) n →
      intertwiningMatrix π μ ω s = rawMatrix q ((spectralVar π s)^2)⁻¹ β n := by
  have hq' := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hz (s : ℂ) : spectralVar π s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  constructor
  · intro H s hs hd hr
    exact Matrix.ext fun i j => mul_left_cancel₀ hd
      ((hM s hs i j).trans (entryTest_specialize hq (hz s) hr H i j))
  intro H i j
  apply mul_left_cancel₀ (mul_ne_zero hD (badParameters_ne hq n))
  apply polynomial_eq_of_halfplane hq' n
  intro s hs
  simp only [eval_mul]
  by_cases hd : D.eval (spectralVar π s) = 0
  · simp only [spectralVar] at hd
    rw [hd,zero_mul,zero_mul,zero_mul]
  by_cases he : (badParameters q n).eval (spectralVar π s) = 0
  · simp only [spectralVar] at he
    rw [he,mul_zero,zero_mul,zero_mul]
  have hr := regular_of_eval (hz s) he
  have hx := hM s hs i j
  rw [H s hs hd hr] at hx
  have hb := (reversedCore_normalize hq (hz s) hr β).2 i j
  simp only [spectralVar] at hx hb
  rw [← hx,hb]
  ring

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.Difference
public import RamifiedSiegelSeries.InsertionDifference

/-! # Evaluation of the additive unit sums on one denominator layer -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]

theorem gauss_unit_change [Fintype (Level π 1)] (hp : Irreducible π)
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ) {a : O} (ha : IsUnit a) :
    rankOneGauss hψ χ a = rankOneGauss hψ χ (-1) * χ (algebraMap O F (-a)) := by
  have hs := hχ.2.2.1 _ ha.neg
  obtain ⟨u,hu⟩ := ha.neg
  rw [rankOneGauss,rankOneGauss,sum_mul]
  refine Fintype.sum_equiv (Units.mulLeft (Units.map (residue π 1).toMonoidHom u)) _ _
    fun x => ?_
  change _ = tameResidue π χ (residue π 1 ↑u * x) * hψ.level 1 (_ * (residue π 1 ↑u * x)) * _
  rw [hu, hχ.residue_mul hp, hχ.residue_apply hp ha.neg, map_neg (residue π 1),
    map_neg (residue π 1), map_one, neg_neg, one_mul]
  linear_combination -(tameResidue π χ x * hψ.level 1 (-residue π 1 a * x)) * hs

def digitWeight (π : O) (χ : F → ℂ) (N : ℕ) (x : Level π 1) : ℂ :=
  tameResidue π χ x ^ (N+1)

omit [IsDomain O] [IsDiscreteValuationRing O] in
@[simp] theorem digitWeight_zero (π : O) (χ : F → ℂ) (N : ℕ) :
    digitWeight π χ N 0 = 0 := by simp [digitWeight]

theorem digitWeight_parity (hp : Irreducible π) (hχ : TameQuadratic π χ) (N : ℕ)
    (x : Level π 1) :
    digitWeight π χ N x =
      if N % 2 = 1 then (if x = 0 then 0 else 1) else tameResidue π χ x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a,rfl⟩ := residue_surjective _ _ x
  have ha := unit_of_first_ne hp hx
  rw [digitWeight,ite_eq_right hx,hχ.residue_apply hp ha]
  split
  · rw [show N+1 = 2*(N/2+1) by omega,pow_mul,hχ.2.2.1 _ ha,one_pow]
  · rw [show N+1 = 2*(N/2)+1 by omega,pow_succ,pow_mul,hχ.2.2.1 _ ha,one_pow,one_mul]

variable [∀ k, Fintype (Level π k)]

def layerSum (hψ : ConductorZero π ψ) (χ : F → ℂ) (N k : ℕ) (d : O) : ℂ :=
  ∑ x : Level π (k+1), digitWeight π χ N (firstResidue π k x) *
    hψ.level (k+1) (-residue π (k+1) d * x)

omit [IsDiscreteValuationRing O] in
theorem layerSum_split (hψ : ConductorZero π ψ) (χ : F → ℂ) (N k : ℕ) (d : O) :
    layerSum hψ χ N k d =
      (∑ x : Level π 1, digitWeight π χ N x *
        hψ.level (k+1) (-residue π (k+1) d * residue π (k+1) (Quotient.out x))) *
        ∑ y : Level π k, hψ.level k (-residue π k d * y) := by
  rw [layerSum, ← Equiv.sum_comp (splitLevel hψ.ne k).symm, Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change digitWeight π χ N (firstResidue π k (putDigit π k (x,y))) *
    hψ.level (k+1) (-residue π (k+1) d * putDigit π k (x,y)) = _
  rw [firstResidue_putDigit,putDigit,mul_add,AddChar.map_add_eq_mul,level_phase,mul_assoc]

variable {p : Params} {a : O} {k N : ℕ}

theorem layerSum_deep (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (χ : F → ℂ) (N e : ℕ) (ha : IsUnit a) :
    layerSum hψ χ N (e+1) (π^e*a) = 0 := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  rw [layerSum_split, orthogonal_scalar (hψ.primitive hm e)
    (neg_ne_zero.mpr (unit_pow_nonzero hp ha (Nat.lt_succ_self e))),mul_zero]

theorem layerSum_inside (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ)) (N k : ℕ) (a : O) :
    layerSum hψ χ N k (π^(k+1)*a) = p.q^(k+1) * U p N := by
  have hq0 : p.q ≠ 0 := hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hs : (∑ x, digitWeight π χ N x) = p.q * U p N := by
    simp_rw [digitWeight_parity hp hχ]
    unfold U
    split
    · have h (x : Level π 1) : (if x = 0 then (0:ℂ) else 1) = 1 - (if x = 0 then 1 else 0) := by
        split <;> simp
      simp_rw [h, sum_sub_distrib]
      simp [← Nat.card_eq_fintype_card, ← hq]
      field_simp
    · rw [hχ.residue_sum hp,mul_zero]
  have he : residue π k (π^(k+1)*a) = 0 :=
    (residue_zero_iff _ _ _).mpr (dvd_mul_of_dvd_left (pow_dvd_pow π k.le_succ) _)
  rw [layerSum_split,he,map_mul,map_pow,residue_pow_zero]
  simp only [zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one,sum_const,card_univ,
    nsmul_eq_mul,hs,← Nat.card_eq_fintype_card,level_card hp.ne_zero k,Nat.cast_pow,← hq]
  ring

theorem layerSum_edge (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1)) (N k : ℕ) (ha : IsUnit a) :
    layerSum hψ χ N k (π^k*a) = p.q^(k+1) * V p N (χ (algebraMap O F (-a))) := by
  have hq0 : p.q ≠ 0 := hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hz : p.z ≠ 0 := fun h => hq0 (by simp [Params.q,h])
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have ht (x : Level π 1) :
      hψ.level (k+1) (-residue π (k+1) (π^k*a) * residue π (k+1) (Quotient.out x)) =
        hψ.level 1 (-residue π 1 a * x) := by
    have he : residue π 1 (Quotient.out x) = x := Ideal.Quotient.mk_out x
    rw [← map_neg, ← map_mul, hψ.level_apply]
    conv_rhs => rw [← he, ← map_neg, ← map_mul, hψ.level_apply, pow_one (algebraMap O F π)]
    simp only [map_mul, map_neg, map_pow, pow_succ, mul_inv_rev]
    field_simp [hψ.map_ne]
  rw [layerSum_split,show residue π k (π^k*a) = 0 from
    (residue_zero_iff _ _ _).mpr (dvd_mul_right _ _)]
  simp only [ht,neg_zero,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,nsmul_eq_mul,
    mul_one,← Nat.card_eq_fintype_card,level_card hp.ne_zero k,Nat.cast_pow,← hq]
  simp_rw [digitWeight_parity hp hχ]
  unfold V
  split
  · have H (x : Level π 1) : (if x = 0 then (0:ℂ) else 1) * hψ.level 1 (-residue π 1 a * x) =
        hψ.level 1 (-residue π 1 a * x) - (if x = 0 then 1 else 0) := by
      by_cases he : x = 0 <;> simp [he]
    simp_rw [H, sum_sub_distrib, orthogonal_scalar (hψ.primitive hm 0)
      (neg_ne_zero.mpr (first_ne_of_unit hp ha)), sum_ite_eq', mem_univ, ite_true]
    rw [pow_succ]
    field_simp
    ring
  · rw [← rankOneGauss,gauss_unit_change hp hψ hχ ha,← hg,Insertion.L,pow_succ,Params.q]
    field_simp

end RamifiedSiegelSeries.Local

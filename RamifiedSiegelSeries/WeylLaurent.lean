module

public import RamifiedSiegelSeries.WeylIwasawa
public import RamifiedSiegelSeries.CenteredEquation

/-! # Laurent dependence of the inducing factor

Writing the inverse norm as q^k / q^j gives a monomial denominator
X^k, independent of the complex parameter, where X = q^(-s).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O}
    [Finite (Level π 1)]

theorem inverseNorm_ratio (hp : Irreducible π) {x : F} (hx : x ≠ 0) :
    ∃ k j : ℕ, inverseNorm π F x * (Nat.card (Level π 1) : ℝ)^j =
      (Nat.card (Level π 1) : ℝ)^k := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective O x
  have ha : a ≠ 0 := by
    intro h
    exact hx (by rw [← he,h,map_zero,zero_div])
  have hb' := nonZeroDivisors.ne_zero hb
  have hr : x * algebraMap O F b = algebraMap O F a := by
    rw [← he, div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hb')]
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hp
  obtain ⟨j,v,hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb' hp
  have H := congrArg (inverseNorm π F) hr
  have hm := inverseNorm_spec F hp
  refine ⟨k,j,?_⟩
  rwa [hm.1, hv, hu, map_mul, map_mul (algebraMap O F), hm.1 (algebraMap O F ↑v),
    hm.1 (algebraMap O F ↑u), hm.2.1 _ v.isUnit, hm.2.1 _ u.isUnit, one_mul, one_mul,
    map_pow, map_pow (algebraMap O F), hm.map_pow, hm.map_pow, hm.2.2] at H

theorem real_power_cpow {q : ℝ} (hq : 0 ≤ q) (s : ℂ) (r : ℕ) :
    ((q^r : ℝ) : ℂ)^s = ((q:ℂ)^s)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Complex.ofReal_mul, Complex.ofReal_mul_cpow hq, ih, pow_succ']

theorem centered_laurent (hp : Irreducible π) (ω : F → ℂ) (n : ℕ) {x : F} (hx : x ≠ 0) :
    ∃ P D : Polynomial ℂ, (∀ z : ℂ, z ≠ 0 → D.eval z ≠ 0) ∧
      ∀ s : ℂ, D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * centered π ω n s x =
        P.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) := by
  obtain ⟨k,j,he⟩ := inverseNorm_ratio hp hx
  refine ⟨C (centered π ω n 0 x) * X^j,X^k,fun z hz => ?_,fun s => ?_⟩
  · rw [eval_pow,eval_X]
    exact pow_ne_zero _ hz
  let q : ℂ := Nat.card (Level π 1)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq' : (0 : ℝ) ≤ Nat.card (Level π 1) := Nat.cast_nonneg _
  have h0 : q^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq)
  have hpos := (inverseNorm_spec F hp).pos hp hx
  have H := congrArg (fun u : ℝ => (u:ℂ)^s) he
  rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hpos.le, real_power_cpow hq', real_power_cpow hq',
    Complex.ofReal_natCast] at H
  have hz : (q^(-s))^k * (inverseNorm π F x : ℂ)^s = (q^(-s))^j := by
    rw [Complex.cpow_neg, inv_pow, inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero k h0)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k h0), one_mul]
    apply mul_right_cancel₀ (pow_ne_zero j h0)
    rw [mul_assoc _ _ ((q ^ s)^j), inv_mul_cancel₀ (pow_ne_zero j h0), mul_one]
    exact H
  simp only [eval_mul, eval_C, eval_pow, eval_X, centered, inducing, ite_eq_right hx, zero_add]
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  change (q^(-s))^k * (ω x * ((inverseNorm π F x : ℂ)^s * _)) = _ * (q^(-s))^j
  rw [← hz]
  ring


open Matrix in
theorem sectionAt_integral {n : ℕ} {ω : F → ℂ} (hp : Irreducible π)
    (ht : IsUnit (2:O)) (hω : TameQuadratic π ω) (s : ℂ) (j : Fin (n+1))
    {K : Block n O} (hk : K ∈ symplecticGroup (Fin n) O) :
    sectionAt π ω s j (K.map (algebraMap O F)) =
      sectionAt π ω 0 j (K.map (algebraMap O F)) := by
  obtain ⟨t,⟨P,Q,D,a,b,c,d,_,hk',hc,hd,he⟩,_⟩ :=
    weyl_cover hp ht (SymplecticGroup.map_mem hk (algebraMap O F))
  have he' := he
  rw [Matrix.mul_assoc, ← Matrix.map_mul] at he'
  obtain ⟨A,B,E,hP,_,hm⟩ := integral_parabolic hk (mul_mem (weyl_symplectic O t) hk') he'
  rw [fromBlocks_map, fromBlocks_inj] at hm
  have hu := (isUnit_iff_isUnit_det _).mp (long_parabolic_det hP)
  have hdec (z : ℂ) :
      sectionAt π ω z j (K.map (algebraMap O F)) =
        ω (algebraMap O F d.det) * (ω (algebraMap O F E.det) * if t=j then 1 else 0) := by
    have hs := sectionAt_standard hp hω z j
    have hpar := SymplecticGroup.map_mem hP (algebraMap O F)
    rw [fromBlocks_map, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2] at hpar
    rw [he, hs.1.2.2 _ _ _ _ hk' (fun i j => by simpa using hc i j),
      hs.1.2.1 _ _ _ hpar, hs.weyl_apply hp t, ← hm.2.2.2,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [centered, inducing_unit (inverseNorm_spec F hp) n z hd,
      inducing_unit (inverseNorm_spec F hp) n z hu]
  rw [hdec s, hdec 0]

end RamifiedSiegelSeries.Local

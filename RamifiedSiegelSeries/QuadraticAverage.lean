module

public import RamifiedSiegelSeries.QuadraticExists
public import RamifiedSiegelSeries.LevelProjection
public import RamifiedSiegelSeries.LevelCard

/-!
# Quadratic integrals on finite valuation rings (§2.6, Lemma 2.8)

The sum at depth one is the Gauss sum of the given tame character.
Averaging high-digit translations at greater depths restricts the sum
to multiples of π. Dividing the variable by π removes two powers from
the conductor. Surjective reduction preserves normalized sums.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} {ω : F → ℂ} {ψ : AddChar F ℂ} {a : O}

private theorem average_surjection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f) (g : B → ℂ) :
    (∑ x, g (f x)) / (Fintype.card A : ℂ) = (∑ y, g y) / (Fintype.card B : ℂ) := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),mul_comm (∑ x, _),mul_comm (∑ y, g y)]
  trans ∑ y : B, ∑ x : A, g (y + f x)
  · rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun y _ => ?_
    obtain ⟨a, rfl⟩ := hf y
    simpa [Function.comp_def] using (Equiv.sum_comp (Equiv.addLeft a) (g ∘ f)).symm
  · rw [sum_comm, ← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addRight (f x)) g

private theorem square_count {K : Type*} [Field K] [Fintype K]
    (h2 : ringChar K ≠ 2) (χ : K → ℂ)
    (hm : ∀ x y, χ (x*y) = χ x * χ y) (h0 : χ 0 = 0)
    (hs : ∀ x, x ≠ 0 → χ x ^ 2 = 1) (hnt : ∃ t, t ≠ 0 ∧ χ t ≠ 1)
    (y : K) : ((univ.filter (fun x : K => x^2 = y)).card : ℂ) = χ y + 1 := by
  have hχ (x : K) (hx : x ≠ 0) (he : quadraticChar K x = 1) : χ x = 1 := by
    obtain ⟨b, rfl⟩ := (quadraticChar_one_iff_isSquare hx).mp he
    rw [hm,← sq,hs b (left_ne_zero_of_mul hx)]
  have hr : (quadraticChar K y : ℂ) = χ y := by
    by_cases hy : y = 0
    · simp [hy,h0]
    rcases quadraticChar_dichotomy hy with h|h
    · rw [h,hχ y hy h,Int.cast_one]
    obtain ⟨t,ht,ht'⟩ := hnt
    have ht'' := (quadraticChar_eq_neg_one_iff_not_one ht).mpr (mt (hχ t ht) ht')
    have he := hχ (y*t) (mul_ne_zero hy ht) (by rw [map_mul,h,ht'']; norm_num)
    rw [hm,(sq_eq_one_iff.mp (hs t ht)).resolve_left ht',mul_neg_one] at he
    rw [h,Int.cast_neg,Int.cast_one,← he,neg_neg]
  have h := congrArg (Int.cast : ℤ → ℂ) (quadraticChar_card_sqrts h2 y)
  simpa only [Set.toFinset_ofPred, Int.cast_natCast,Int.cast_add,Int.cast_one,hr] using h

theorem quadratic_average_one [Fintype (Level π 1)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hψ : ConductorZero π ψ) (ha : IsUnit a) :
    (∑ u : Level π 1, hψ.level 1 (residue π 1 a*u^2)) =
      rankOneGauss hψ ω (-1) * ω (algebraMap O F a) := by
  let : (Ideal.span {π ^ 1}).IsMaximal := by
    rw [pow_one, ← hp.maximalIdeal_eq]
    infer_instance
  let : Field (Level π 1) := Ideal.Quotient.field _
  have hchar : ringChar (Level π 1) ≠ 2 := by
    intro h
    apply (ht.map (residue π 1)).ne_zero
    rw [map_ofNat]
    simpa only [h, Nat.cast_ofNat] using (ringChar.Nat.cast_ringChar (R := Level π 1))
  have hs (x : Level π 1) (hx : x ≠ 0) : tameResidue π ω x ^ 2 = 1 := by
    obtain ⟨b,rfl⟩ := residue_surjective π 1 x
    have hb := unit_of_first_ne hp hx
    rw [hω.residue_apply hp hb, hω.2.2.1 b hb]
  obtain ⟨t,ht',hne⟩ := hω.2.2.2
  have hc := square_count hchar _ (hω.residue_mul hp) tameResidue_zero hs
    ⟨residue π 1 t,first_ne_of_unit hp ht',by rwa [hω.residue_apply hp ht']⟩
  trans ∑ y : Level π 1, (tameResidue π ω y + 1) * hψ.level 1 (residue π 1 a*y)
  · rw [← sum_fiberwise univ (fun x : Level π 1 => x^2)]
    refine sum_congr rfl fun y _ => ?_
    rw [← hc, ← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  simp only [add_mul,one_mul,sum_add_distrib,orthogonal_scalar (hψ.primitive hm 0)
    (first_ne_of_unit hp ha), add_zero]
  rw [rankOneGauss,sum_mul]
  obtain ⟨u,hu⟩ := ha.map (residue π 1)
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun y => ?_
  change _ = tameResidue π ω (↑u*y) * hψ.level 1 (-residue π 1 (-1)*(↑u*y)) * _
  rw [hu,hω.residue_mul hp,hω.residue_apply hp ha,map_neg,map_one,neg_neg,one_mul]
  linear_combination -(tameResidue π ω y * hψ.level 1 (residue π 1 a*y)) * hω.2.2.1 a ha

private theorem quadratic_restrict {R : Type*} [CommRing R] [Fintype R]
    {η : AddChar R ℂ} (hη : Primitive η) {b c : R} (hb : b^2 = 0)
    (hc : IsUnit (2*c)) :
    (∑ x, η (c*x^2)) = ∑ x, if b*x = 0 then η (c*x^2) else 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card R : ℂ) ≠ 0)
  trans ∑ y : R, ∑ x : R, η (c*(x+b*y)^2)
  · rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_congr rfl fun y _ =>
      (Equiv.sum_comp (Equiv.addRight (b*y)) (fun x => η (c*x^2))).symm
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h (y : R) : c*(x+b*y)^2 = c*x^2 + (2*c*(b*x))*y := by
    rw [add_sq,mul_pow,hb]
    ring
  simp only [h,AddChar.map_add_eq_mul,← mul_sum]
  split
  · rename_i hx
    simp [hx,AddChar.map_zero_eq_one,mul_comm]
  · rename_i hx
    have hn : 2*c*(b*x) ≠ 0 := fun h => hx (hc.mul_left_cancel (h.trans (mul_zero _).symm))
    rw [orthogonal_scalar hη hn,mul_zero,mul_zero]

variable [∀ r, Fintype (Level π r)]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Reduction by a single level, valid for arbitrary coefficients. -/
theorem quadratic_average_lower (hψ : ConductorZero π ψ) (a : O) (r : ℕ) :
    (∑ u : Level π (r+1), hψ.level (r+1) (residue π (r+1) (π*a)*u^2)) /
      (Fintype.card (Level π (r+1)) : ℂ) =
    (∑ u : Level π r, hψ.level r (residue π r a*u^2)) / (Fintype.card (Level π r) : ℂ) := by
  rw [← average_surjection (lowerLevel π r).toAddMonoidHom (lowerLevel_surjective π r)
    (fun u => hψ.level r (residue π r a * u^2))]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← timesPi_residue,timesPi_mul,hψ.compatible,map_pow]
  rfl

theorem quadratic_average_step (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (ha : IsUnit a) (k : ℕ) :
    (∑ u : Level π (k+2), hψ.level (k+2) (residue π (k+2) a*u^2)) /
      (Fintype.card (Level π (k+2)) : ℂ) =
    (∑ u : Level π k, hψ.level k (residue π k a*u^2)) /
      (Fintype.card (Level π k) : ℂ) / (Nat.card (Level π 1) : ℂ) := by
  let b := (residue π (k+2) π)^(k+1)
  have hb : b^2 = 0 := by
    unfold b
    rw [← pow_mul,show (k+1)*2 = (k+2)+k by omega,pow_add,residue_pow_zero,zero_mul]
  have hc : IsUnit (2 * residue π (k+2) a) := by
    simpa only [map_mul,map_ofNat] using (ht.mul ha).map (residue π (k+2))
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have hs : (∑ u : Level π (k+2), hψ.level (k+2) (residue π (k+2) a*u^2)) =
      ∑ u : Level π (k+1), hψ.level (k+1) (residue π (k+1) (π*a) * u^2) := by
    rw [quadratic_restrict (hψ.primitive hm (k+1)) hb hc]
    symm
    refine Fintype.sum_of_injective (timesPi π (k+1)) (timesPi_injective hψ.ne _) _ _ ?_ ?_
    · intro x hx
      exact ite_eq_right (fun he => hx ((timesPi_range _ _ _).mp
        ((residue_annihilator hψ.ne _ _).mp he)))
    intro x
    rw [ite_eq_left ((residue_annihilator hψ.ne _ _).mpr
      ((timesPi_range _ _ _).mpr ⟨x,rfl⟩))]
    obtain ⟨c,rfl⟩ := residue_surjective π (k+1) x
    rw [timesPi_residue,← map_pow,← map_mul,← map_pow,← map_mul,
      show a*(π*c)^2 = π*(π*a*c^2) by ring,← timesPi_residue,hψ.compatible]
  rw [hs,← quadratic_average_lower hψ a k,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card,level_card hψ.ne (k+2),level_card hψ.ne (k+1),
    pow_succ _ (k+1),Nat.cast_mul,div_mul_eq_div_div]

/-- Lemma 2.8 on any quotient of sufficiently high level. The factor z
may be either square root of the size of the residue field. -/
theorem quadratic_average {z : ℂ} {k r : ℕ} (hp : Irreducible π) (ht : IsUnit (2:O))
    (hω : TameQuadratic π ω) (hψ : ConductorZero π ψ)
    (hz : z^2 = (Nat.card (Level π 1) : ℂ)) (ha : IsUnit a) (hk : k ≤ r) :
    (∑ u : Level π r, hψ.level r (residue π r (π^(r-k)*a)*u^2)) /
      (Fintype.card (Level π r) : ℂ) =
    (z⁻¹)^k * (if k%2=1 then rankOneGauss hψ ω (-1) / z * ω (algebraMap O F a) else 1) := by
  induction hk with
  | @step m h ih =>
    rw [Nat.succ_sub h,pow_succ' π (m-k),mul_assoc,quadratic_average_lower]
    exact ih
  | refl =>
    rw [Nat.sub_self,pow_zero,one_mul]
    induction k using Nat.twoStepInduction with
    | zero =>
      have := levelZero_subsingleton π
      simp [Subsingleton.elim (residue π 0 a) 0,AddChar.map_zero_eq_one]
    | one =>
      rw [quadratic_average_one hp ht hω hψ ha,← Nat.card_eq_fintype_card,← hz,
        ite_eq_left (by decide : 1%2=1),pow_one]
      simp only [div_eq_mul_inv,← inv_pow]
      ring
    | more k ih _ =>
      rw [quadratic_average_step hp ht hψ ha,ih,← hz,pow_add,inv_pow _ 2,
        show (k+2)%2 = k%2 by omega]
      ring

end RamifiedSiegelSeries.Local

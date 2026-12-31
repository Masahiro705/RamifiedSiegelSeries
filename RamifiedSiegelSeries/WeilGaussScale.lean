module

public import RamifiedSiegelSeries.WeilPhase
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Scaling a nondegenerate finite quadratic Gauss sum

Orthogonal coordinates reduce the scaling law for each column to that for
a single square. Multiplication over columns gives the quadratic determinant
character to the dimension of the quadratic space, including dimension zero.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype K] [DecidableEq K]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}

private theorem scale_square (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) {a : K} (ha : a ≠ 0) :
    (∑ x : K, ψ (a * x^2)) = (quadraticChar K a : ℂ) * ∑ x : K, ψ (x^2) := by
  have hψa : ψ.mulShift a ≠ 0 :=
    mt (ψ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr ha)).mp hψ
  change (∑ x : K, ψ.mulShift a (x^2)) = _
  rw [square_sum h2 hψa, square_sum h2 hψ, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun y => ?_
  change (quadraticChar K y : ℂ) * ψ (a*y) =
    (quadraticChar K a : ℂ) * ((quadraticChar K (a*y) : ℂ) * ψ (a*y))
  have hs : (quadraticChar K a : ℂ)^2 = 1 := by exact_mod_cast quadraticChar_sq_one ha
  rw [map_mul (quadraticChar K), Int.cast_mul, ← mul_assoc, ← mul_assoc, ← sq, hs, one_mul]

omit [Fintype K] [DecidableEq K] in
private theorem factor_sum {W : Type*} [Fintype W] (ψ : AddChar K ℂ) (u : Fin n → W → K) :
    (∑ x : Fin n → W, ψ (∑ i, u i (x i))) = ∏ i, ∑ y, ψ (u i y) := by
  rw [Fintype.prod_sum (fun i y => ψ (u i y))]
  refine sum_congr rfl fun x _ => ?_
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

/-- The one-column scaling law, with no restriction on the Witt index. -/
theorem gauss_scale_column (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) {a : K} (ha : a ≠ 0) :
    (∑ v : V, ψ (a * (B v v / 2))) =
      (quadraticChar K a : ℂ)^finrank K V * ∑ v : V, ψ (B v v / 2) := by
  let : Invertible (2:K) := invertibleOfNonzero h2
  let : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨hs⟩
  let c := fun i => B (b i) (b i) / 2
  have hc (i) : c i ≠ 0 := by
    refine div_ne_zero ?_ h2
    obtain ⟨v,hv⟩ := hp (b.coord i)
    have he : B (b i) v = 1 := by
      change B.flip v (b i) = 1
      rw [hv]
      simp [Basis.coord_apply]
    intro hz
    rw [← b.sum_equivFun v, map_sum, sum_eq_zero] at he
    · exact zero_ne_one he
    intro j _
    have hij : B (b i) (b j) = 0 := by
      by_cases hij : i = j
      · exact hij ▸ hz
      exact hb hij
    simp [hij]
  have hq (x : Fin (finrank K V) → K) :
      B (b.equivFun.symm x) (b.equivFun.symm x) / 2 = ∑ i, c i * (x i)^2 := by
    rw [Basis.equivFun_symm_apply, map_sum, sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [LinearMap.map_sum₂, sum_eq_single_of_mem j hj]
    · rw [LinearMap.map_smul₂,map_smul,smul_eq_mul,smul_eq_mul]
      unfold c
      ring
    intro i _ hij
    rw [LinearMap.map_smul₂,map_smul,hb hij,smul_zero,smul_zero]
  have he (t : K) : (∑ v : V, ψ (t * (B v v / 2))) =
      ∏ i, ∑ y : K, ψ (t * (c i * y^2)) := by
    rw [← factor_sum ψ (fun i (y : K) => t * (c i * y^2))]
    refine Fintype.sum_equiv b.equivFun.symm.toEquiv _ _ (fun x => ?_) |>.symm
    change ψ (∑ i, t * (c i * x i ^ 2)) =
      ψ (t * (B (b.equivFun.symm x) (b.equivFun.symm x) / 2))
    rw [hq,mul_sum]
  have hone := he 1
  simp only [one_mul] at hone
  rw [he,hone]
  have hscale (i) : (∑ y : K, ψ (a * (c i * y^2))) =
      (quadraticChar K a : ℂ) * ∑ y : K, ψ (c i * y^2) := by
    have hψc : ψ.mulShift (c i) ≠ 0 :=
      mt (ψ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr (hc i))).mp hψ
    simpa only [AddChar.mulShift_apply, mul_left_comm (c i) a] using scale_square h2 hψc ha
  simp only [hscale,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

/-- Scaling each column of a tuple by the corresponding coefficient of a
diagonal quadratic form contributes only the character of its determinant. -/
theorem gauss_scale_diagonal (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (a : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    (∑ x : Fin n → V, ψ (∑ i, a i * (B (x i) (x i) / 2))) =
      (quadraticChar K (∏ i, a i) : ℂ) ^ finrank K V * ∑ x : Fin n → V, ψ (halfNorm B x) := by
  simp only [halfNorm, tuplePair, sum_div]
  rw [factor_sum ψ (fun i (v : V) => a i * (B v v / 2)),
    factor_sum ψ (fun (_ : Fin n) (v : V) => B v v / 2)]
  simp_rw [fun i => gauss_scale_column hs hp h2 hψ (ha i)]
  rw [prod_mul_distrib, prod_pow, map_prod, Int.cast_prod]

omit [Fintype K] [DecidableEq K] in
private theorem gauss_pair (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) :
    (∑ y, ψ (B y y / 2)) * (∑ x, ψ (-(B x x / 2))) = (Fintype.card V : ℂ) := by
  have ho (v : V) (hv : v ≠ 0) : ∑ x, ψ (B v x) = 0 := by
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hv
    obtain ⟨w,rfl⟩ := hp f
    change B v w = 1 at hf
    obtain ⟨a,ha⟩ : ∃ a, ψ a ≠ 1 := by
      by_contra! h
      exact hψ (AddChar.ext _ _ h)
    apply Local.vanish_of_translation _ (Equiv.addLeft (a • w)) ha
    intro x
    simp [hf,AddChar.map_add_eq_mul]
  trans ∑ v, ψ (B v v / 2) * ∑ x, ψ (B v x)
  · rw [mul_sum]
    simp_rw [sum_mul]
    conv_rhs => simp only [mul_sum]
    rw [sum_comm (f := fun v x => ψ (B v v / 2) * ψ (B v x))]
    refine sum_congr rfl fun x _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.addRight x) _ _ (fun v => ?_)
    change _ = ψ (B (v+x) (v+x) / 2) * ψ (-(B x x / 2))
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [map_add,LinearMap.add_apply,hs x v]
    field_simp
    ring
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp
  exact fun v _ hv => by rw [ho v hv, mul_zero]

/-- The square of the phase depends only on the dimension over an odd field. -/
theorem weilGamma_sq_general (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) :
    weilGamma B ψ ^ 2 = (quadraticChar K (-1) : ℂ)^finrank K V := by
  let χ := (quadraticChar K (-1) : ℂ)^finrank K V
  have hχ : χ^2 = 1 := by
    unfold χ
    rw [pow_right_comm]
    have h : (quadraticChar K (-1) : ℂ)^2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))
    rw [h,one_pow]
  have he := gauss_scale_column hs hp h2 hψ (neg_ne_zero.mpr one_ne_zero)
  simp only [neg_one_mul] at he
  have hg := gauss_pair hs hp h2 hψ
  rw [he,mul_left_comm,← sq,Module.card_eq_pow_finrank (K := K) (V := V),Nat.cast_pow] at hg
  have hq : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weilGamma,mul_pow,pow_right_comm,inv_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_natCast,inv_pow]
  change _ = χ
  apply mul_left_cancel₀ (pow_ne_zero (finrank K V) hq)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), one_mul,← hg]
  change _ = χ * _ * χ
  rw [mul_right_comm,← sq,hχ,one_mul]

theorem weilGamma_ne_zero (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) : weilGamma B ψ ≠ 0 := by
  have hq : (quadraticChar K (-1) : ℂ)^2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))
  have hn : (quadraticChar K (-1) : ℂ) ≠ 0 := fun h => by rw [h] at hq; norm_num at hq
  intro h
  have he := weilGamma_sq_general hs hp h2 hψ
  rw [h,zero_pow (by decide : 2 ≠ 0)] at he
  exact pow_ne_zero _ hn he.symm

end RamifiedSiegelSeries.FiniteFourier

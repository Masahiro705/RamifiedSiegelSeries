module

public import RamifiedSiegelSeries.WeilRepresentation
public import RamifiedSiegelSeries.WeilWeyl
public import RamifiedSiegelSeries.WeilGaussScale
public import RamifiedSiegelSeries.LeviCharacter

/-!
# Determining the action of the Levi subgroup

The scalar is a character. For diagonal matrices it is the quotient of
two quadratic sums, by applying a Bruhat relation to the delta function
at zero. Conjugation of transvections extends the evaluation to GL.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix Local Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}

local notation "L" => ((Fin n → V) → ℂ)
local notation "G" => (L ≃ₗ[ℂ] L)
local notation "GL" => GeneralLinearGroup (Fin n) K
local notation "Sp" => symplecticGroup (Fin n) K

private def changeEquiv (a : GL) : G where
  toFun f x := f (rightMul x a.val)
  invFun f x := f (rightMul x (a⁻¹).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by funext x; simp [rightMul_mul,rightMul_one]
  right_inv f := by funext x; simp [rightMul_mul,rightMul_one]

variable (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)
    (R : symplecticGroup (Fin n) K →* (((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)))
    (hR : ∀ g, Implements ψ (symplecticAction hs n g) (R g))
    (hu : ∀ (S : Sym n K) f, R (spUpper S) f = unipotent B ψ S f)

include hp hψ hR in
theorem levi_scalar (a : GL) (f : L) (x : Fin n → V) :
    R (spLevi a) f x = R (spLevi a) 1 0 * f (rightMul x a.val) := by
  have h : Implements ψ (symplecticAction hs n (spLevi a)) (changeEquiv a) := by
    intro b u
    rw [symplecticAction_levi]
    have e (v : L) : leviAction (fun _ => 1) a v = changeEquiv a v := by
      funext y
      simp [leviAction,changeEquiv]
    simpa only [e] using levi_covariance ψ (fun _ => 1) a b u
  obtain ⟨c,hc⟩ := Implements.scalar hp hψ (hR (spLevi a)) h
  rw [hc f,hc 1]
  change c * f (rightMul x a.val) = (c * 1) * _
  rw [mul_one]

def leviScalar : GL →* ℂ where
  toFun a := R (spLevi a) 1 0
  map_one' := by rw [spLevi_one, map_one R]; rfl
  map_mul' a b := by
    rw [spLevi_mul, map_mul, mul_apply_eq_comp, levi_scalar hs hp hψ R hR a]
    simp [show rightMul (0 : Fin n → V) a.val = 0 by funext i; simp [rightMul]]

variable [Fintype K]

local notation "C₀" => ((weilGamma B ψ ^ n)⁻¹ *
  ((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ finrank K V) ^ n)

private theorem fourier_origin (f : L) :
    fourier B ψ f 0 =
      ((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ finrank K V) ^ n * ∑ x, f x := by
  simp [fourier,AddChar.map_zero_eq_one]

include hp hψ hR hu h2 in
private theorem levi_bruhat_sum (a : GL) (ha : a.val.IsSymm) (hi : (a⁻¹).val.IsSymm) :
    leviScalar hs hp hψ R hR a =
      C₀ * ∑ x : Fin n → V, ψ (pair (halfGram B x) (a⁻¹).val) := by
  have hw := weil_weyl_of_upper hs hp h2 hψ R hR hu
  have hδ : R (spWeyl n K) (point 0) = C₀ • (1 : L) := by
    rw [hw]
    funext x
    simp [fourier, point, AddChar.map_zero_eq_one]
  have hc : C₀ ≠ 0 := by
    intro h
    have h0 : (point 0 : L) = 0 := (R (spWeyl n K)).injective (by rw [hδ,h,zero_smul,map_zero])
    simpa [point] using congrFun h0 0
  have hd (S : Sym n K) : R (spUpper S) (point 0) = point 0 := by
    rw [hu]
    funext x
    by_cases h : x = 0
    · simp [h,unipotent,halfGram,pair,point,AddChar.map_zero_eq_one]
    simp [unipotent,point,h]
  have hz (S : Sym n K) (f : L) : R (spUpper S) f 0 = f 0 := by
    rw [hu]
    simp [unipotent,halfGram,pair,AddChar.map_zero_eq_one]
  have he := congrArg (fun g => R g (point 0) 0) (spLevi_bruhat a ha hi)
  simp only [map_mul,mul_apply_eq_comp,hd,hδ,map_smul,Pi.smul_apply,smul_eq_mul,hz] at he
  replace he := mul_left_cancel₀ hc he.symm
  rw [hw,Pi.smul_apply,smul_eq_mul,fourier_origin,hu,← mul_assoc] at he
  change R (spLevi a) 1 0 = _
  simpa only [unipotent, Pi.one_apply, mul_one] using he

variable [DecidableEq K]

private def detTwist (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) : K →* ℂ where
  toFun a := (quadraticChar K a : ℂ) ^ d
  map_one' := by simp
  map_mul' a b := by rw [map_mul,Int.cast_mul,mul_pow]

include hp hψ hR hu h2 in
private theorem levi_diagonal (a : GL) (t : Fin n → K) (hd : a.val = diagonal t) :
    leviScalar hs hp hψ R hR a = (quadraticChar K a.val.det : ℂ)^finrank K V := by
  let c := leviScalar hs hp hψ R hR
  have ht : ∀ i, t i ≠ 0 := by
    have he := a.det_ne_zero
    rw [hd,det_diagonal,prod_ne_zero_iff] at he
    exact fun i => he i (mem_univ i)
  have ha : a.val.IsSymm := by rw [hd]; exact isSymm_diagonal _
  have hi : (a⁻¹).val.IsSymm := by
    rw [GeneralLinearGroup.coe_inv]
    exact ha.inv
  have h₁ := levi_bruhat_sum hs hp h2 hψ R hR hu 1
    (by simp [isSymm_one]) (by simp [isSymm_one])
  have hpair (x : Fin n → V) : pair (halfGram B x) 1 = halfNorm B x := by
    simp [pair,halfGram,Matrix.one_apply,halfNorm,tuplePair,sum_div]
  simp only [map_one,inv_one,Units.val_one,hpair] at h₁
  have ht' (x : Fin n → V) :
      pair (halfGram B x) (diagonal t) = ∑ i, t i * (B (x i) (x i) / 2) := by
    simp [pair,halfGram,diagonal_apply,mul_comm]
  have h := levi_bruhat_sum hs hp h2 hψ R hR hu a⁻¹ hi (by rw [inv_inv]; exact ha)
  simp only [inv_inv,hd,ht'] at h
  rw [gauss_scale_diagonal hs hp h2 hψ t ht,mul_left_comm,← h₁,mul_one,
    ← det_diagonal,← hd] at h
  have hsquare : ((quadraticChar K a.val.det : ℂ)^finrank K V)^2 = 1 := by
    rw [pow_right_comm]
    have hq : (quadraticChar K a.val.det : ℂ)^2 = 1 := by exact_mod_cast quadraticChar_sq_one a.det_ne_zero
    rw [hq,one_pow]
  apply mul_right_cancel₀ ((Group.isUnit (a⁻¹)).map c).ne_zero
  change c a * c a⁻¹ = _ * c a⁻¹
  rw [← map_mul,mul_inv_cancel,map_one]
  change c a⁻¹ = _ at h
  rw [h,← sq,hsquare]

include hp hψ hR hu h2 in
/-- Covariance and the upper action force the quadratic determinant twist. -/
theorem weil_levi_of_upper (a : GL) (f : L) :
    R (spLevi a) f = leviAction (fun u => (quadraticChar K u : ℂ)) a f := by
  have hc := levi_character h2 (leviScalar hs hp hψ R hR) (detTwist K (finrank K V))
    (fun b ⟨t,ht⟩ => levi_diagonal hs hp h2 hψ R hR hu b t ht) a
  funext x
  rw [levi_scalar hs hp hψ R hR]
  exact congrArg (fun z => z * f (rightMul x a.val)) hc

end RamifiedSiegelSeries.FiniteFourier

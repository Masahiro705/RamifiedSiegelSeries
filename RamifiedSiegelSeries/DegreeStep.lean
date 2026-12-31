module

public import RamifiedSiegelSeries.DegreeInitial

/-! # Exact degree of the one-step correction -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion Polynomial
open scoped Classical

variable {m n e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)]

namespace Sharp

def fixedParams (hψ : ConductorZero π ψ) (ω : F → ℂ) (z T : ℂ) : Params :=
  ⟨z,1,T,rankOneGauss hψ ω (-1) / z⟩

variable {z : ℂ} (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))

omit [IsFractionRing O F] in
theorem fixed_g_ne (hp : Irreducible π) (hψ : ConductorZero π ψ) (hω : TameQuadratic π ω)
    (hz : z^2 = (Nat.card (Level π 1) : ℂ)) (T : ℂ) :
    (fixedParams hψ ω z T).g ≠ 0 := by
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs := hω.2.2.1 _ (isUnit_one (M := O)).neg
  rw [map_neg,map_one] at hs
  have hu : ω (-1) ≠ 0 := fun he => by simp [he] at hs
  have hh := hω.gauss_sq hp hψ (isUnit_one (M := O)).neg
  exact div_ne_zero (fun h => mul_ne_zero hu hq (by simpa [h] using hh.symm))
    (fun h => hq (by rw [← hz,h]; norm_num))

include hp ht hω hz

theorem step_degree {B : Fin m → ℕ} {β : Fin m → O} {a : O}
    (hb : ∀ i, IsUnit (β i)) (ha : IsUnit a) (hm : ∀ i, B i ≤ e+1) :
    ∃ L : ℂ[X], L ≠ 0 ∧ L.natDegree = e+2 ∧
      L.coeff (e+2) = Insertion.P (fixedParams hψ ω z 1) B (signs ω β) (e+2) *
        V (fixedParams hψ ω z 1) (r B (e+2)) (ω (algebraMap O F (-a))) ∧
      ∀ χ : F → ℂ, TameQuadratic π χ →
        (∀ u : O, IsUnit u → χ (algebraMap O F u) = ω (algebraMap O F u)) →
        levelDifference hψ χ (diagonalData π B β) (π^e*a) (π^(e+1)*a) (e+2) =
          L.eval (χ (algebraMap O F π))⁻¹ := by
  let p := fixedParams hψ ω z 1
  let v := ω (algebraMap O F (-a))
  let u := signs ω β
  let l := Insertion.P p B u (e+1) * (U p (r B (e+1)) - V p (r B (e+1)) v)
  let b := Insertion.P p B u (e+2) * V p (r B (e+2)) v
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hg : p.g ≠ 0 := fixed_g_ne hp hψ hω hz 1
  have hn (c : O) (hc : IsUnit c) : ω (algebraMap O F c) ≠ 0 :=
    fun he => by simpa [he] using hω.2.2.1 c hc
  have hq : p.q ≠ 0 := pow_ne_zero _ hz0
  have hne : b ≠ 0 := by
    apply mul_ne_zero
    · unfold Insertion.P
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ hz0))
        (prod_ne_zero_iff.mpr fun i _ => ?_)
      · simp [p,fixedParams]
      split
      · exact mul_ne_zero hg (hn _ (hb i).neg)
      exact one_ne_zero
    unfold V
    split
    · exact neg_ne_zero.mpr (inv_ne_zero hq)
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hz0) hg) (hn _ ha.neg)
  let L := C l * X^(e+1) + C b * X^(e+2)
  have he : L.coeff (e+2) = b := by simp [L]
  refine ⟨L,fun H => hne (by simp [← he,H]),natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le _).trans (Nat.le_succ _)))
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))) (he.trans_ne hne),he,?_⟩
  intro χ hχ hw
  let t := (χ (algebraMap O F π))⁻¹
  have hgc : z * (fixedParams hψ ω z t).g = rankOneGauss hψ χ (-1) := by
    rw [rankOneGauss_eq hp hψ hw]
    exact mul_div_cancel₀ _ hz0
  have hu : signs χ β = u := funext fun i => hw _ (hb i).neg
  rw [levelDifference_one_step hp ht hψ hχ (p := fixedParams hψ ω z t) hz hgc
    (by simp [fixedParams,t]) hb ha hm,hu,hw _ ha.neg]
  simp only [oneStepCoeff,L,l,b,eval_add,eval_mul,eval_C,eval_pow,eval_X,
    Insertion.P,U,V,Insertion.L,Params.q,p,fixedParams,v,t,one_mul,one_pow]
  ring

end Sharp
end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.Marked
public import RamifiedSiegelSeries.SharpDegree

/-! # Boundary cases for the upper coefficient of the local integral -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Sharp
open Matrix Finset Insertion Polynomial
open scoped Classical

variable {m n h c D b d e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)]
    {A : Fin n → ℕ} {α : Fin n → O} {t : Fin (n+1)} {x z : ℂ}

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))

include hp ht

theorem marked_raise (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h) (he : h ≤ e)
    (H : Marked hψ ω A α h t D x) : Marked hψ ω A α e t D x := by
  obtain ⟨P,hd,hc,heval⟩ := H
  refine ⟨P,hd,hc,fun χ f hχ hw hf => ?_⟩
  have hdv (i) : diagonalData π A α i ∣ π^h :=
    (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hm i)) _)
  rw [periodSum_diag_lower hp ht hψ hf.1 hdv he,heval χ f hχ hw hf]

theorem marked_zero (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h) (hc : c ≤ h)
    (hl : (c+1)*(n-t.val) + excess c A < D) :
    Marked hψ ω A α h t D 0 := by
  have ha (i) : π^A i ∣ diagonalData π A α i ∧ diagonalData π A α i ∣ π^A i :=
    ⟨dvd_mul_right _ _,(hα i).dvd_mul_right.mp dvd_rfl⟩
  obtain ⟨P,hd,_,he⟩ := threshold hp ht hψ (ω ∘ algebraMap O F) A _ ha hm hc t
  exact ⟨P,hd.trans hl.le,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl),he⟩

include hz in
theorem marked_empty (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h)
    (hk : n - t.val = 0) : Marked hψ ω A α h t 0 1 := by
  refine ⟨1,by simp,by simp,fun χ f hχ hw hf => ?_⟩
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  let T := (χ (algebraMap O F π))⁻¹
  rw [hf.unique (standardSection_tame hp hχ t),
    periodSum_rank_coeff hp ht hψ hχ (p := fixedParams hψ χ z T) hz
      (mul_div_cancel₀ _ hz0) (one_mul T).symm A α hα hm, hk, rankPolynomial,rankPoly_zero,eval_one]

omit ht [IsFractionRing O F] in
include hω hz in
theorem fixed_four : (fixedParams hψ ω z 1).g^4 = 1 := by
  have hn : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs := hω.2.2.1 _ (isUnit_one (M := O)).neg
  rw [map_neg,map_one] at hs
  change (rankOneGauss hψ ω (-1) / z)^4 = 1
  rw [show 4 = 2*2 from rfl,pow_mul,div_pow,hω.gauss_sq hp hψ (isUnit_one (M := O)).neg,
    hz,mul_div_cancel_right₀ _ hn,hs]

end RamifiedSiegelSeries.Local.Sharp

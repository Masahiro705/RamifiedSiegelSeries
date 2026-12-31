module

public import RamifiedSiegelSeries.Marked
public import RamifiedSiegelSeries.InsertionCancellationProduct
import RamifiedSiegelSeries.StablePolynomial

/-! # Cancellation in the local series for a diagonal form with unit entries -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Sharp
open Matrix Finset Polynomial Insertion Insertion.Cancellation

variable {n : ℕ}

private def unitPairs (q G : ℂ) (u : Fin n → ℂ) : ℂ[X] :=
  pairs q (G^2) (n/2) * if n%2 = 1 then lin (G^n * ∏ i, u i) else 1

private theorem unit_form {p : Params} {q G : ℂ} (u : Fin n → ℂ)
    (hp : p.pi = 1) (hg : p.z * p.g = G) (hG : G^4 = q^2) :
    unitRankPoly p u = (unitPairs q G u).comp (C p.T * X) := by
  have he (j : ℕ) : (G ^ (2*j+1)) ^ 2 = G^2 * q^(2*j) := by
    rw [pow_succ G (2*j), mul_pow, ← pow_mul, show 2*j*2 = 4*j by omega, pow_mul, hG, ← pow_mul,
      mul_comm]
  rw [unitRankPoly, hg, hp, one_mul, unitPairs, mul_comp, pairs, Polynomial.prod_comp]
  congr 1
  · apply prod_congr rfl
    intro j _
    rw [sub_comp, one_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow, he]
  · split <;> simp only [lin, add_comp, mul_comp, one_comp, C_comp, X_comp]

private theorem unit_pairs_zero {q : ℝ} {G : ℂ} {k : ℕ} (u : Fin n → ℂ)
    (hq : 1 < q) (hG : G ≠ 0) (hu : ∀ i, u i ≠ 0) (hk : k ≤ n) (v : ℕ → ℂ) :
    (unitPairs q G u).coeff k = 0 ↔ criterion v 0 n k := by
  rw [unitPairs, criterion]
  split
  · have hn : G^n * ∏ i, u i ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hG) (prod_ne_zero_iff.mpr fun i _ ↦ hu i)
    exact iff_of_false (one_end hq (pow_ne_zero _ hG) hn (by omega)) (by omega)
  · rw [mul_one, pairs_iff hq (pow_ne_zero _ hG) (by omega)]
    omega

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)] {z : ℂ}

/-- When every exponent is zero the local polynomial is a monomial, possibly
zero. The cancellation test then depends only on the two parities. -/
theorem marked_unit (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    {α : Fin n → O} {t : Fin (n+1)} (hα : ∀ i, IsUnit (α i)) (v : ℕ → ℂ)
    (hv : ∀ i : Fin n, signs ω α i = v i.val) :
    ∃ x, Marked hψ ω (fun _ : Fin n ↦ 0) α 0 t (n-t.val) x ∧
      (x = 0 ↔ criterion v 0 n (n-t.val)) := by
  let G := rankOneGauss hψ ω (-1)
  let q := (Nat.card (Level π 1) : ℝ)
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast residue_card_gt_one hm
  have hz0 : z ≠ 0 := fun h ↦ (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hG : G^4 = (q:ℂ)^2 := by
    have hs := hω.2.2.1 _ (isUnit_one (M := O)).neg
    rw [map_neg, map_one] at hs
    rw [show 4 = 2*2 by rfl, pow_mul, show G^2 = _ from
      hω.gauss_sq hp hψ (isUnit_one (M := O)).neg, mul_pow, hs, one_mul]
    simp [q]
  have hG0 : G ≠ 0 := by
    have h := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
    intro e
    exact pow_ne_zero 2 h (by rw [← hG,e]; norm_num)
  let x := (unitPairs q G (fun i : Fin n ↦ v i.val)).coeff (n-t.val)
  refine ⟨x, ⟨C x * X^(n-t.val), (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _),
    by rw [coeff_C_mul_X_pow, ite_eq_left rfl], ?_⟩, ?_⟩
  · intro χ f hχ hw hf
    let T := (χ (algebraMap O F π))⁻¹
    let p := fixedParams hψ ω z T
    have hg : p.z * p.g = G := mul_div_cancel₀ _ hz0
    have hg' : p.z * p.g = rankOneGauss hψ χ (-1) := by
      rw [rankOneGauss_eq hp hψ hw]
      exact hg
    have hu : signs χ α = signs ω α := funext fun i ↦ hw _ (hα i).neg
    rw [hf.unique (standardSection_tame hp hχ t),
      periodSum_rank_coeff hp ht hψ hχ (p := p) hz hg' (one_mul T).symm _ _ hα
        (fun _ ↦ le_rfl) t, hu, funext hv, rankPolynomial, sum_const_zero, rankPoly,
      unit_form _ (show p.pi = 1 by rfl) hg hG, coeff_rescale,
      eval_mul, eval_C, eval_pow, eval_X]
    rfl
  · refine unit_pairs_zero _ hq hG0 (fun i hi ↦ ?_) (Nat.sub_le _ _) v
    have hs : signs ω α i ^ 2 = 1 := hω.2.2.1 _ (hα i).neg
    rw [hv i] at hs
    simp [hi] at hs

end RamifiedSiegelSeries.Local.Sharp

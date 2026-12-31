module

public import RamifiedSiegelSeries.ExplicitEquation

/-!
# Nonzero eigenseries and the gamma-free ratio equation

The last Weyl value is one before the change of basis. Every eigenseries
therefore has constant coefficient βⁿ. This justifies division on
punctured neighborhoods even for a Fourier index at which some of the
standard sections have identically zero Fourier coefficient.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Polynomial MeasureTheory Filter Finset
open scoped Topology

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n h : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ} {ψ : AddChar F ℂ} {T : Matrix (Fin n) (Fin n) O}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))
    (hn : 0 < n) (hψ : ConductorZero π ψ) (hT : (T+Tᵀ).det ≠ 0)

include hl hv hp ht hω hψ in
omit [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F] in
theorem krawtchoukSeries_polynomial (hb : PolarBound π h T) (β : ℂ) (j : Fin (n+1)) :
    ∃ P : ℂ[X], P.natDegree ≤ (h+1)*n ∧ P.eval 0 = β^n ∧
      ∀ s : ℂ, krawtchoukSeries π μ ψ T ω β s j = P.eval (spectralVar π s) := by
  choose S hdeg hdiv he using siegelSeries_polynomial hl hv hp ht hψ hb hω
  let K := cFullCol (Nat.card (Level π 1) : ℝ) β n j.val
  have hn : S (Fin.last n) = 1 := by
    apply polynomial_eq_of_halfplane (residue_card_gt_one (π := π)
      (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)) n
    intro s _
    rw [eval_one, ← he, siegelSeries_last hl hv hp hψ hω]
  refine ⟨∑ i, C (K i) * S i, natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_le _ _).trans ((hdeg i).trans (Nat.mul_le_mul_left _ (Nat.sub_le n _)))),
    ?_,fun s => ?_⟩
  · rw [eval_finsetSum, sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
    · simp [K,cFullCol,hn]
    intro i _ hi
    obtain ⟨P,hP⟩ := hdiv i
    have hne : n - i.val ≠ 0 := by
      have : i.val ≠ n := fun h => hi (Fin.ext h)
      omega
    simp [hP, hne]
  · simp only [eval_finsetSum,eval_mul,eval_C,krawtchoukSeries,he,K,spectralVar]

include hl hv hp ht hω hsq hβ hn hψ hT

theorem siegel_ratio_equation (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, ∀ j : Fin (n+1),
      let L := fun r i => krawtchoukSeries π μ ψ T ω β r i
      L t j ≠ 0 ∧ L (-t) j ≠ 0 ∧
      L t j / L t 0 = fullRatio (Nat.card (Level π 1) : ℝ) (spectralU π t) n j.val *
        (L (-t) j / L (-t) 0) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  obtain ⟨h,hb⟩ := exists_polarBound hp hT
  have h0 : β ≠ 0 := by
    intro hz
    exact div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by rw [← hβ,hz]; simp)
  let L := fun r i => krawtchoukSeries π μ ψ T ω β r i
  have hL (a : ℂ) : ∀ᶠ t in 𝓝[≠] a, ∀ j, L t j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    obtain ⟨P,_,he,hP⟩ := krawtchoukSeries_polynomial hl hv hp ht hω hψ hb β j
    have hne : P ≠ 0 := by
      intro h
      rw [h,eval_zero] at he
      exact pow_ne_zero n h0 he.symm
    filter_upwards [polynomial_ne_zero_punctured hm hne a] with t ht
    exact (hP t).trans_ne ht
  obtain ⟨γ,_,_,H⟩ := siegel_scalar_equation hl hv hp ht hω hsq hβ hn hψ hT
  filter_upwards [H s,hL s,(tendsto_neg_punctured s).eventually (hL (-s))] with t hh ht ht'
  intro j
  refine ⟨ht j,ht' j,?_⟩
  have hf := hh.2.1
  have hz := hf 0
  simp only [Fin.val_zero, fullRatio, pow_zero, cPoch, Normalization.poch_zero,
    div_one,mul_one] at hz
  dsimp only [L]
  rw [← mul_div_assoc,div_eq_div_iff (ht 0) (ht' 0)]
  apply mul_left_cancel₀ hh.2.2.2.1
  rw [← mul_assoc,← hf j,mul_comm _ (krawtchoukSeries _ _ _ _ _ _ t 0), ← mul_assoc, ← hz]
  ring

end RamifiedSiegelSeries.Local

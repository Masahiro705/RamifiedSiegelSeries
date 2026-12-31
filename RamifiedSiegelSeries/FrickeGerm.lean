module

public import RamifiedSiegelSeries.FrickeRaw
public import RamifiedSiegelSeries.SiegelMeromorphic

/-! # From polynomial comparison to meromorphic equality

The punctured-neighborhood statement is independent of any choices of
values at the exceptional parameters. Both spectral directions are
regular on a sufficiently small punctured neighborhood of each point.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial MeasureTheory Filter Matrix
open scoped Topology

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ} {π : O}
    [Finite (Level π 1)]

/-- The variable u = q^(2s) in the terminating expressions. -/
def spectralU (π : O) [Finite (Level π 1)] (s : ℂ) := ((spectralVar π s)^2)⁻¹

theorem spectralU_neg (π : O) [Finite (Level π 1)] (s : ℂ) :
    spectralU π (-s) = (spectralU π s)⁻¹ := by
  simp [spectralU,spectralVar,Complex.cpow_neg]

theorem spectralU_ne_zero (π : O) [Finite (Level π 1)] (s : ℂ) :
    spectralU π s ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr
    (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))))

theorem spectralU_eq_cpow (π : O) [Finite (Level π 1)] (s : ℂ) :
    spectralU π s = (Nat.card (Level π 1) : ℂ)^(2*s) := by
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [spectralU,spectralVar,Complex.cpow_neg,inv_pow,inv_inv,sq,two_mul,Complex.cpow_add _ _ hq]

theorem tendsto_neg_punctured (s : ℂ) :
    Tendsto (fun t : ℂ => -t) (𝓝[≠] s) (𝓝[≠] (-s)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact fun e => ht (neg_injective e)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)}
    {ω : F → ℂ} {β : ℂ} {q : ℝ} {M : ℂ → Square n}
    {D : ℂ[X]} {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}

theorem germ_raw_of_entryTest (hq : 1 < q) (hp : Irreducible π)
    (hD : D ≠ 0) (hP : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval (spectralVar π s) * intertwiningMatrix π μ ω s i j = (P i j).eval (spectralVar π s))
    (hTest : entryTest q β D P)
    (hm : ∀ i j, MeromorphicOn (fun s => M s i j) Set.univ)
    (ha : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → M s = intertwiningMatrix π μ ω s)
    (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, Full.Regular q (spectralU π t*q/(q:ℂ)^n) n ∧
      M t = rawMatrix q (spectralU π t) β n := by
  let m := Nat.card (Level π 1)
  have hm' : 1 < m := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  let N (t : ℂ) (i j : Fin (n+1)) :=
    rationalContinuation m (P i j) D (fun w => intertwiningMatrix π μ ω w i j) t
  have hmn (i j) : ∀ᶠ t in 𝓝[≠] s, M t i j = N t i j := by
    refine meromorphic_eq_of_halfplane n (hm i j)
      (rationalContinuation_meromorphicOn hm' hD (P i j)
        (fun w => intertwiningMatrix π μ ω w i j)) ?_ s
    intro w hw
    rw [ha w hw]
    exact (rationalContinuation_agree (P := P i j) (D := D) (q := m) (s := w)
      (f := fun t => intertwiningMatrix π μ ω t i j) (hP w hw i j)).symm
  have he : ∀ᶠ t in 𝓝[≠] s, ∀ i j, M t i j = N t i j :=
    eventually_all.mpr fun i => eventually_all.mpr (hmn i)
  filter_upwards [he,polynomial_ne_zero_punctured hm' hD s,
    polynomial_ne_zero_punctured hm' (badParameters_ne hq n) s] with t ht hd hr
  have hz : (m:ℂ)^(-t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (by omega)))
  have hreg := regular_of_eval hz hr
  refine ⟨hreg, Matrix.ext fun i j => ?_⟩
  rw [ht i j]
  apply mul_left_cancel₀ hd
  exact (rationalContinuation_mul (P i j) (fun w => intertwiningMatrix π μ ω w i j) hd).trans
    (entryTest_specialize hq hz hreg hTest i j)

end RamifiedSiegelSeries.Local

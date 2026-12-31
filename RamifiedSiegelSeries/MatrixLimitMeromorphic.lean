module

public import RamifiedSiegelSeries.MatrixLimitEquation
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Meromorphic continuation and the functional equation on arbitrary columns

A polynomial denominator gives only isolated exceptional points in the
centered complex variable. Meromorphic germs are defined on punctured
neighborhoods, so at such points in the half-plane of convergence the
original value of the integral can be retained.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial MeasureTheory Matrix Filter
open scoped Topology

variable {q n : ℕ} {D : ℂ[X]}

theorem polynomial_ne_zero_punctured (hq : 1 < q) (hD : D ≠ 0) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, D.eval ((q:ℂ)^(-t)) ≠ 0 := by
  have h : AnalyticOnNhd ℂ (fun t : ℂ => D.eval ((q:ℂ)^(-t))) Set.univ :=
    fun t _ => analyticAt_eval_neg_cpow D (Nat.cast_ne_zero.mpr (by omega)) t
  refine (h s trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
  have hzero : (fun t : ℂ => D.eval ((q:ℂ)^(-t))) = fun _ => 0 :=
    h.eq_of_eventuallyEq analyticOnNhd_const he
  apply hD
  apply polynomial_eq_of_halfplane hq 0
  intro t _
  rw [eval_zero]
  exact congrFun hzero t

open scoped Classical in
/-- A representative equal to the prescribed function wherever the
denominator vanishes. These isolated values do not change the germ. -/
def rationalContinuation (q : ℕ) (P D : ℂ[X]) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  if D.eval ((q:ℂ)^(-s)) = 0 then f s else P.eval ((q:ℂ)^(-s)) / D.eval ((q:ℂ)^(-s))

theorem rationalContinuation_meromorphicOn (hq : 1 < q) (hD : D ≠ 0) (P : ℂ[X]) (f : ℂ → ℂ) :
    MeromorphicOn (rationalContinuation q P D f) Set.univ := by
  intro s _
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply ((analyticAt_eval_neg_cpow P hn s).meromorphicAt.div
    (analyticAt_eval_neg_cpow D hn s).meromorphicAt).congr
  filter_upwards [polynomial_ne_zero_punctured hq hD s] with t ht
  rw [rationalContinuation, ite_eq_right ht]
  rfl

theorem rationalContinuation_agree {P : ℂ[X]} {f : ℂ → ℂ} {s : ℂ}
    (he : D.eval ((q:ℂ)^(-s)) * f s = P.eval ((q:ℂ)^(-s))) :
    rationalContinuation q P D f s = f s := by
  unfold rationalContinuation
  split
  · rfl
  · rename_i hn
    rw [div_eq_iff hn, mul_comm, he]

theorem rationalContinuation_mul (P : ℂ[X]) (f : ℂ → ℂ) {s : ℂ}
    (hn : D.eval ((q:ℂ)^(-s)) ≠ 0) :
    D.eval ((q:ℂ)^(-s)) * rationalContinuation q P D f s = P.eval ((q:ℂ)^(-s)) := by
  rw [rationalContinuation, ite_eq_right hn, mul_div_cancel₀ _ hn]

theorem functional_equation_linear {M : Square n} {a b : CVec n} {γ : ℂ}
    (he : ∀ j, ∑ i, M i j * a i = γ * b j) (c : CVec n) :
    ∑ i, (M *ᵥ c) i * a i = γ * ∑ j, c j * b j := by
  simp_rw [mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm _ (c j), mul_assoc]

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {h : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] [MeasurableSpace F]
    {μ : Measure (Sym2 (Fin n) → F)} {ψ : AddChar F ℂ} {ω : F → ℂ}
    {T : Matrix (Fin n) (Fin n) O}

/-- The matrix and local coefficient are meromorphic continuations of
the integrals. The row equation also holds on arbitrary columns. -/
def MeromorphicEquation (π : O) [Finite (Level π 1)] (μ : Measure (Sym2 (Fin n) → F))
    (ψ : AddChar F ℂ) (T : Matrix (Fin n) (Fin n) O) (ω : F → ℂ) (D : ℂ[X]) : Prop :=
  ∃ (M : ℂ → Square n) (γ : ℂ → ℂ),
    (∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s, D.eval ((Nat.card (Level π 1) : ℂ)^(-t)) ≠ 0) ∧
    (∀ i j, MeromorphicOn (fun s => M s i j) Set.univ) ∧
    MeromorphicOn γ Set.univ ∧
    (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      M s = intertwiningMatrix π μ ω s ∧ γ s = localCoefficient π μ ψ T ω s) ∧
    (∀ s : ℂ, D.eval ((Nat.card (Level π 1) : ℂ)^(-s)) ≠ 0 → ∀ j,
      ∑ i, M s i j * siegelSeries π μ ψ T ω (-s) i = γ s * siegelSeries π μ ψ T ω s j) ∧
    (∀ s : ℂ, D.eval ((Nat.card (Level π 1) : ℂ)^(-s)) ≠ 0 → ∀ c : CVec n,
      ∑ i, (M s *ᵥ c) i * siegelSeries π μ ψ T ω (-s) i =
        γ s * ∑ j, c j * siegelSeries π μ ψ T ω s j)

variable [Finite (Level π 1)]

theorem meromorphic_functional_equation (hp : Irreducible π) (hD : D ≠ 0)
    {P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]}
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval ((Nat.card (Level π 1) : ℂ)^(-s)) * intertwiningMatrix π μ ω s i j =
        (P i j).eval ((Nat.card (Level π 1) : ℂ)^(-s)))
    (hpoly : PolynomialEquation π μ ψ T ω h D P) : MeromorphicEquation π μ ψ T ω D := by
  obtain ⟨S,G,_,_,_,hG,_,hall⟩ := hpoly
  let q := Nat.card (Level π 1)
  have hq : 1 < q := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  let d := (h+1)*n
  have hden : X^d * D ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hD
  let M : ℂ → Square n := fun s => Matrix.of fun i j =>
    rationalContinuation q (P i j) D (fun t => intertwiningMatrix π μ ω t i j) s
  let γ := rationalContinuation q G (X^d * D) (localCoefficient π μ ψ T ω)
  have hrow (s : ℂ) (hs : D.eval ((q:ℂ)^(-s)) ≠ 0) (j : Fin (n+1)) :
      ∑ i, M s i j * siegelSeries π μ ψ T ω (-s) i = γ s * siegelSeries π μ ψ T ω s j := by
    have hz : (q:ℂ)^(-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
      (.inl (Nat.cast_ne_zero.mpr (by omega)))
    have hn : (X^d * D).eval ((q:ℂ)^(-s)) ≠ 0 := by
      rw [eval_mul, eval_pow, eval_X]
      exact mul_ne_zero (pow_ne_zero _ hz) hs
    have hM' (i : Fin (n+1)) : D.eval ((q:ℂ)^(-s)) * M s i j = (P i j).eval ((q:ℂ)^(-s)) :=
      rationalContinuation_mul (P i j) (fun t => intertwiningMatrix π μ ω t i j) hs
    have hG' : (X^d * D).eval ((q:ℂ)^(-s)) * γ s = G.eval ((q:ℂ)^(-s)) :=
      rationalContinuation_mul _ _ hn
    apply mul_left_cancel₀ hn
    rw [← mul_assoc _ (γ s), hG', eval_mul, eval_pow, eval_X, mul_assoc]
    refine Eq.trans ?_ (hall s j)
    apply congrArg (((q:ℂ)^(-s))^d * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hM']
  refine ⟨M,γ,polynomial_ne_zero_punctured hq hD,fun i j => ?_,
    rationalContinuation_meromorphicOn hq hden G _,?_,hrow,
    fun s hs => functional_equation_linear (hrow s hs)⟩
  · exact rationalContinuation_meromorphicOn hq hD (P i j)
      (fun t => intertwiningMatrix π μ ω t i j)
  · intro s hs
    refine ⟨Matrix.ext fun i j => ?_, ?_⟩
    · exact rationalContinuation_agree (P := P i j) (D := D) (q := q) (s := s)
        (f := fun t => intertwiningMatrix π μ ω t i j) (hM s hs i j)
    · apply rationalContinuation_agree
      rw [eval_mul, eval_pow, eval_X]
      exact hG s hs

end RamifiedSiegelSeries.Local

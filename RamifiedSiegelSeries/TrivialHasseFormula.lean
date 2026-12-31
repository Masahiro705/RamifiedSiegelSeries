module

public import RamifiedSiegelSeries.TrivialHassePadic

/-! # Gunji's Theorem 4.1 coefficient on diagonal integral data -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse.Trivial
open Local Local.PadicModel Insertion Filter Matrix
open scoped Topology

variable {p m e : ℕ} [Fact p.Prime]

def numerator (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) (σ : ℂ) : ℂ :=
  let z := (Real.sqrt p : ℂ)
  let W := z^(m+1) * (p:ℂ)^(-σ)
  let D := ∑ i, A i
  if m%2=1 then
    let χ := localValue (extend A e) (extend α a)
    conicZeta A α * z^D * (z*W)^(e+2-(D+e)%2) * (1-W^2) * (1-χ/(z*(z*W)))
  else
    let χ := localValue A α
    (-conicZeta (extend A e) (extend α a)) * z^(D+e) * W^(e+2-D%2) *
      (1-(z*W)^2) * (1-χ*z/W)

def denominator (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) (σ : ℂ) : ℂ :=
  let z := (Real.sqrt p : ℂ)
  let W := z^(m+1) * (p:ℂ)^(-σ)
  if m%2=1 then 1-localValue (extend A e) (extend α a)*W
  else 1-localValue A α*(z*W)

def conicStep (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) (σ : ℂ) : ℂ :=
  numerator A α a e σ / denominator A α a e σ

theorem denominator_ne (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s, denominator A α a e σ ≠ 0 := by
  have hm : 1 < p := (Fact.out : p.Prime).one_lt
  have h (b : ℂ) : ∀ᶠ σ in 𝓝[≠] s, 1-b*((p : ℂ)^(-σ)) ≠ 0 := by
    let D := (1:Polynomial ℂ) - Polynomial.C b * Polynomial.X
    have hd : D ≠ 0 := by
      intro he
      simpa [D] using congrArg (Polynomial.eval (0:ℂ)) he
    simpa [D] using polynomial_ne_zero_punctured hm hd s
  unfold denominator
  split <;> simp only [← mul_assoc] <;> apply h

variable (h2 : p ≠ 2) {A : Fin m → ℕ} {α : Fin m → ℤ_[p]} {a : ℤ_[p]}
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)
include h2 hα ha

theorem regularStep_mul (A : Fin m → ℕ) (e : ℕ) (σ : ℂ) :
    regularStep A α a e σ * denominator A α a e σ = numerator A α a e σ := by
  let z := (Real.sqrt p : ℂ)
  let W := z^(m+1) * (p:ℂ)^(-σ)
  have hz : z ≠ 0 := by unfold z; have : 0 < p := NeZero.pos _; positivity
  have hw : W ≠ 0 := mul_ne_zero (pow_ne_zero _ hz)
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne p))))
  have hu : ∀ i, IsUnit (extend α a i) := by
    intro i
    cases i using Fin.lastCases <;> simp [ha,hα]
  unfold regularStep denominator numerator
  dsimp only
  by_cases hn : m%2=1
  · rw [ite_eq_left hn,ite_eq_left hn,ite_eq_left hn]
    have hc := localValue_parity h2 hu (extend A e)
    rw [Fin.sum_univ_castSucc] at hc
    simp only [extend_old,extend_last] at hc
    linear_combination conicZeta A α * z^(∑ i, A i) * even_closed hz hw hc e
  rw [ite_eq_right hn,ite_eq_right hn,ite_eq_right hn,pow_add _ (∑ i, A i) e]
  linear_combination conicZeta (extend A e) (extend α a) * z^(∑ i, A i) *
    odd_closed hz hw (localValue_parity h2 hα A) e

theorem regularStep_eq_conicStep {σ : ℂ} (hd : denominator A α a e σ ≠ 0) :
    regularStep A α a e σ = conicStep A α a e σ :=
  (eq_div_iff hd).mpr (regularStep_mul h2 hα ha A e σ)

theorem gunjiStep_conic {ω : ℚ_[p] → ℂ} {ψ : AddChar ℚ_[p] ℂ}
    (hψ : ConductorZero (p:ℤ_[p]) ψ) (hω : TameQuadratic (p:ℤ_[p]) ω)
    (hπ : ω (p:ℚ_[p]) = 1) (hA : ∀ i, A i ≤ e) (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s, Local.Trivial.gunjiStep hψ ω (Real.sqrt p) A α a e σ =
      conicStep A α a e σ := by
  filter_upwards [denominator_ne A α a e s] with t ht
  rw [gunjiStep_regular h2 hψ hω hα ha hπ hA,regularStep_eq_conicStep h2 hα ha ht]

end RamifiedSiegelSeries.Hasse.Trivial

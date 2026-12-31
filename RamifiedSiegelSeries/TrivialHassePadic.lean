module

public import RamifiedSiegelSeries.TrivialHasseQuotient
public import RamifiedSiegelSeries.HasseGunji

/-!
# Gunji's ordinary discriminant character and Hasse sign over ℚₚ

Every Hilbert symbol is evaluated by a conic over ℚₚ. The primitive
discriminant character at p uses the residue symbol on the unit part
in even valuation, with value zero in odd valuation.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse.Trivial
open Local Local.PadicModel Insertion Filter Matrix
open scoped Topology

variable {p m e : ℕ} [Fact p.Prime]

def conicZeta (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) : ℂ :=
  let d := lines A α
  let D := ∏ i, d i
  conicInvariant d * conicSign D ((-1)^(m/2) * D)

def localValue (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) : ℂ :=
  if (∑ i, A i)%2 = 0 then legendre (discUnit α) else 0

/-- This expression has no denominator depending on the spectral parameter. -/
def regularStep (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) (σ : ℂ) : ℂ :=
  let z := (Real.sqrt p : ℂ)
  let W := z^(m+1) * (p:ℂ)^(-σ)
  z^(∑ i, A i) * (z*W)^(e+1) *
    if m%2=1 then
      conicZeta A α * evenFactor z W (localValue (extend A e) (extend α a))
    else
      conicZeta (extend A e) (extend α a) * oddFactor z W (localValue A α)

variable {ω : ℚ_[p] → ℂ} {ψ : AddChar ℚ_[p] ℂ}
    (h2 : p ≠ 2) (hψ : ConductorZero (p:ℤ_[p]) ψ)
    (hω : TameQuadratic (p:ℤ_[p]) ω)
    {α : Fin m → ℤ_[p]} {a : ℤ_[p]} (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)

include h2 hα in
theorem localValue_parity (A : Fin m → ℕ) : CharParity ((∑ i, A i)%2) (localValue A α) := by
  by_cases h : (∑ i, A i)%2 = 0
  · refine Or.inl ⟨h,?_⟩
    obtain ⟨ω,hω,_,_⟩ := exists_tameQuadratic ℚ_[p] PadicInt.irreducible_p (two_unit p h2)
    rw [localValue,ite_eq_left h,legendre_eq hω (discUnit_isUnit h2 hα)]
    exact hω.2.2.1 _ (discUnit_isUnit h2 hα)
  exact Or.inr ⟨by omega,by rw [localValue,ite_eq_right h]⟩

include h2 hω hα

theorem conicZeta_eq (A : Fin m → ℕ) :
    conicZeta A α = zeta (ω (-1)) A (fun i => ω (α i)) := by
  have hn : legendre (discUnit α) ≠ 0 := by
    rw [legendre_eq hω (discUnit_isUnit h2 hα)]
    exact hω.nonzero ((discUnit_isUnit h2 hα).map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
  apply mul_left_cancel₀ hn
  change conicEta A α = _
  rw [conicEta_eq h2 hω hα,discUnit_legendre h2 hω hα,eta]

theorem localValue_eq (A : Fin m → ℕ) :
    localValue A α = discValue (ω (-1)) A (fun i => ω (α i)) := by
  rw [localValue,discValue,discUnit_legendre h2 hω hα]

include ha in
theorem gunjiStep_regular {A : Fin m → ℕ} (hπ : ω (p:ℚ_[p]) = 1)
    (hA : ∀ i, A i ≤ e) (σ : ℂ) :
    Local.Trivial.gunjiStep hψ ω (Real.sqrt p) A α a e σ = regularStep A α a e σ := by
  have hu : ∀ i, IsUnit (extend α a i) := by
    intro i
    cases i using Fin.lastCases <;> simp [ha,hα]
  have ht : (fun i => ω (extend α a i : ℤ_[p])) =
      extend (fun i => ω (α i)) (ω a) := by
    funext i
    cases i using Fin.lastCases <;> simp
  let P := seriesParams hψ ω (Real.sqrt p) σ
  have hpi : P.pi = 1 := by simp [P,seriesParams,hπ]
  have hk : ω (-1)^2 = 1 := by simpa using hω.2.2.1 _ (isUnit_one (M := ℤ_[p])).neg
  have hsign (t : ℤ_[p]) :
      P.g * ω (algebraMap ℤ_[p] ℚ_[p] (-t)) =
        hasseEpsilon hψ ω (Real.sqrt p) * ω (algebraMap ℤ_[p] ℚ_[p] t) := by
    rw [map_neg,← neg_one_mul (algebraMap ℤ_[p] ℚ_[p] t),hω.1,← mul_assoc]
    rfl
  have h := coefficient_regular P hpi hk
    (hasseEpsilon_sq PadicInt.irreducible_p hψ hω (sqrt_sq p)) hA
    (fun i => hω.2.2.1 _ (hα i)) (hω.2.2.1 _ ha) (fun i => hsign (α i)) (hsign a)
  refine h.trans ?_
  simp only [regular,regularStep,localValue_eq h2 hω hα,localValue_eq h2 hω hu,
    conicZeta_eq h2 hω hα,conicZeta_eq h2 hω hu,ht,PadicInt.algebraMap_apply,
    P,seriesParams,residue_card]

end RamifiedSiegelSeries.Hasse.Trivial

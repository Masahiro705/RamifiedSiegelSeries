module

public import RamifiedSiegelSeries.HassePadic

/-!
# Gunji's recursion for the normalized p-adic integral

The two parity cases use the conic invariant over ℚₚ and the Legendre
symbol of the unit part of the discriminant. A single choice of characters
works for all dimensions and all diagonal data at the given odd prime.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Local Local.PadicModel Insertion Filter Matrix
open scoped Topology

variable {p n e : ℕ} [Fact p.Prime]

/-- The two cases of the coefficient with the positive square root of p.
Here n denotes the length before adjoining the final diagonal entry. -/
def conicStep (ε : ℂ) (A : Fin n → ℕ) (α : Fin n → ℤ_[p])
    (a : ℤ_[p]) (e : ℕ) (σ : ℂ) : ℂ :=
  let z := (Real.sqrt p : ℂ)
  let W := z^(n+1) * (p:ℂ)^(-σ)
  let D := ∑ i, A i
  if n%2=1 then
    let χ := primitiveValue (extend A e) (extend α a)
    ε * conicEta A α * z^D * (z*W)^(e+1+(D+e)%2) *
      (1-W^2) * (1-χ/(z*(z*W))) / (1-χ*W)
  else
    let χ := primitiveValue A α
    (-ε) * conicEta (extend A e) (extend α a) * z^(D+e) * W^(e+1+D%2) *
      (1-(z*W)^2) * (1-χ*z/W) / (1-χ*(z*W))

variable {ω : ℚ_[p] → ℂ} {ψ : AddChar ℚ_[p] ℂ}
    (h2 : p ≠ 2) (hψ : ConductorZero (p:ℤ_[p]) ψ)
    (hω : TameQuadratic (p:ℤ_[p]) ω)
    {α : Fin n → ℤ_[p]} {a : ℤ_[p]} (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)

include h2 hω hα ha in
theorem hasseStep_eq_conicStep (A : Fin n → ℕ) (e : ℕ) (σ : ℂ) :
    hasseStep hψ ω (Real.sqrt p) A α a e σ =
      conicStep (hasseEpsilon hψ ω (Real.sqrt p)) A α a e σ := by
  have hu : ∀ i, IsUnit (extend α a i) := by
    intro i
    cases i using Fin.lastCases <;> simp [ha,hα]
  have ht : (fun i => ω (extend α a i : ℤ_[p])) =
      extend (fun i => ω (α i)) (ω a) := by
    funext i
    cases i using Fin.lastCases <;> simp
  simp only [hasseStep,formula,numerator,denominator,conicStep,residue_card,
    primitiveValue_eq h2 hω hα,primitiveValue_eq h2 hω hu,
    conicEta_eq h2 hω hα,conicEta_eq h2 hω hu,ht,PadicInt.algebraMap_apply]
  split <;> rfl

theorem sqrt_sq (p : ℕ) [Fact p.Prime] :
    (Real.sqrt p : ℂ)^2 = (Nat.card (Level (p:ℤ_[p]) 1) : ℂ) := by
  rw [residue_card,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

include h2 hω hα ha in
theorem gunjiStep_conic {A : Fin n → ℕ} (hπ : ω (p:ℚ_[p]) = 1)
    (hA : ∀ i, A i ≤ e) (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s, gunjiStep hψ ω (Real.sqrt p) A α a e σ =
      conicStep (hasseEpsilon hψ ω (Real.sqrt p)) A α a e σ := by
  have hp := PadicInt.irreducible_p (p := p)
  filter_upwards [hasseDenominator_ne hp ω (Real.sqrt p) A α a e s] with t ht
  rw [gunjiStep_hasse hp hψ hω (sqrt_sq p) (by simpa using hπ) hα ha hA ht,
    hasseStep_eq_conicStep h2 hψ hω hα ha]


/-- For every odd prime, the same two characters realize both the
two-step integral identity and the characteristic descent. The coefficient
uses the conic invariant, with a dimension-independent epsilon factor. -/
theorem exists_conic_recursion (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ (ψ : AddChar ℚ_[p] ℂ) (ω : ℚ_[p] → ℂ) (hψ : ConductorZero (p:ℤ_[p]) ψ),
      let ε := hasseEpsilon hψ ω (Real.sqrt p)
      TameQuadratic (p:ℤ_[p]) ω ∧ ω (p:ℚ_[p]) = 1 ∧ ε^2 = legendre (-1:ℤ_[p]) ∧
      ∀ (n e : ℕ) (A : Fin n → ℕ) (α : Fin n → ℤ_[p]) (a : ℤ_[p]),
        (∀ i, IsUnit (α i)) → IsUnit a → (∀ i, A i ≤ e) →
        let T := diagonal (diagonalData (p:ℤ_[p]) A α)
        let R := raiseForm (p:ℤ_[p]) A α a
        let U := fun j => uncenteredSeries (p:ℤ_[p]) (measure p (n+1)) ψ (R j) ω
        let V := uncenteredSeries (p:ℤ_[p]) (measure p n) ψ T ω
        let S := characteristicSeries (p:ℤ_[p]) (measure p (n+1)) ψ (R e) ω
        let L := characteristicSeries (p:ℤ_[p]) (measure p n) ψ T ω
        ∀ s : ℂ, ∀ᶠ σ in 𝓝[≠] s,
          let X := (p:ℂ)^σ
          let H := conicStep ε A α a e σ
          (∀ i : Fin (n+1), U (e+2) σ i.castSucc - U e σ i.castSucc = H * V σ i) ∧
          X^2 ≠ (p:ℂ)^(n+2) ∧
          ∀ i : Fin (n+2), S σ i =
            ((X^2-(p:ℂ)^(i.val+1)) * Fin.cases 0 (L (σ-1)) i -
              X^2 * H * Fin.lastCases 0 (L σ) i) / (X^2-(p:ℂ)^(n+2)) := by
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  obtain ⟨ψ,hψ⟩ := exists_conductorZero ℚ_[p] hp
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic ℚ_[p] hp ht
  refine ⟨ψ,ω,hψ,hω,hπ,?_,?_⟩
  · rw [hasseEpsilon_sq hp hψ hω (sqrt_sq p),
      legendre_eq hω (isUnit_one (M := ℤ_[p])).neg]
    simp
  intro n e A α a hα ha hA T R U V S L s
  have hl := haarLattice_measurable (n+1) (integer_open p)
  have hv := volume p (n+1)
  have hl' := haarLattice_measurable n (integer_open p)
  have hv' := volume p n
  filter_upwards [
    siegel_two_step_hasse hp hψ hω (sqrt_sq p) hπ hα ha hA hl hv hl' hv' ht s,
    characteristic_recursion_hasse hp hψ hω (sqrt_sq p) hπ hα ha hA hl hv hl' hv' ht hsq s]
    with σ hu hs
  intro X H
  simp only [hasseStep_eq_conicStep h2 hψ hω hα ha,gunjiX,residue_card] at hu hs
  exact ⟨hu,hs.1,hs.2.2⟩

end RamifiedSiegelSeries.Hasse

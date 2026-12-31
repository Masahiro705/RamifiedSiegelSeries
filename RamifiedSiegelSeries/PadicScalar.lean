module

public import RamifiedSiegelSeries.ExplicitEquation
public import RamifiedSiegelSeries.PadicEquation

/-! # All the explicit formulas over the p-adic numbers -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.PadicModel
open Matrix MeasureTheory

variable (p : ℕ) [Fact p.Prime]

/-- Both characters and the choice of the square root are constructed
before the integral Fourier index is specified. The entry comparison
is pointwise on the full sufficient half-plane. -/
theorem scalar_equation (h2 : p ≠ 2) {n : ℕ} (hn : 0 < n) :
    ∃ (ψ : AddChar ℚ_[p] ℂ) (ω : ℚ_[p] → ℂ) (β : ℂ),
    ConductorZero (p : ℤ_[p]) ψ ∧ TameQuadratic (p : ℤ_[p]) ω ∧
    (∀ x, x ≠ 0 → ω x ^ 2 = 1) ∧ ω (p : ℚ_[p]) = 1 ∧ β ^ 2 = ω (-1) / (p:ℂ) ∧
    (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      intertwiningMatrix (p : ℤ_[p]) (measure p n) ω s =
        rawMatrix p ((p:ℂ)^(2*s)) β n) ∧
    ∀ T : Matrix (Fin n) (Fin n) ℤ_[p], (T+Tᵀ).det ≠ 0 →
      (∀ j, AnalyticOnNhd ℂ
        (fun s => siegelSeries (p : ℤ_[p]) (measure p n) ψ T ω s j) Set.univ) ∧
      (∃ h, PolarBound (p : ℤ_[p]) h T ∧
        PolynomialEquation (p : ℤ_[p]) (measure p n) ψ T ω h
          (coreDen p β n) (coreMatrix p β n)) ∧
      ScalarEquation (p : ℤ_[p]) (measure p n) ψ T ω β := by
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  have hl := haarLattice_measurable n (integer_open p)
  have hv := volume p n
  obtain ⟨ψ,hψ⟩ := exists_conductorZero ℚ_[p] hp
  obtain ⟨ω,hω,hsq,hpval⟩ := exists_tameQuadratic ℚ_[p] hp ht
  obtain ⟨β,hβ⟩ := exists_beta (ω (-1) / (p:ℂ))
  have hb : β^2 = ω (-1) / (Nat.card (Level (p : ℤ_[p]) 1) : ℂ) := by
    rw [residue_card, hβ]
  refine ⟨ψ,ω,β,hψ,hω,hsq,hpval,hβ,?_,fun T hT => ?_⟩
  · intro s hs
    rw [intertwiningMatrix_raw hl hv hp ht hω hsq hb hs, spectralU_eq_cpow, residue_card]
  · obtain ⟨h,hd,he⟩ := (siegel_explicit_polynomial hl hv hp ht hω hsq hb hn hψ hT).2.2
    rw [residue_card] at he
    exact ⟨siegelSeries_entire hl hv hp ht hψ hd hω, ⟨h,hd,he⟩,
      siegel_scalar_equation hl hv hp ht hω hsq hb hn hψ hT⟩

end RamifiedSiegelSeries.Local.PadicModel

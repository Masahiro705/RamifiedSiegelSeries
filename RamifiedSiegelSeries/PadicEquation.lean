module

public import RamifiedSiegelSeries.SiegelEquation
public import RamifiedSiegelSeries.HaarNormalized
public import RamifiedSiegelSeries.MatrixLimitUnique
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The ramified Siegel series over the p-adic numbers

For every odd prime and every positive degree, the p-adic integers
give the compact open normalization lattice. Both characters exist,
and one polynomial matrix works simultaneously for every nondegenerate
integral Fourier coefficient.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.PadicModel
open MeasureTheory Polynomial Matrix

variable (p : ℕ) [hp : Fact p.Prime]

scoped instance measurable : MeasurableSpace ℚ_[p] := borel _
scoped instance borelSpace : BorelSpace ℚ_[p] := ⟨rfl⟩

theorem residue_card : Nat.card (Level (p : ℤ_[p]) 1) = p := by
  unfold Level
  rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p]
  exact (Nat.card_congr (PadicInt.residueField (p := p)).toEquiv).trans (Nat.card_zmod p)

scoped instance finite_level : Finite (Level (p : ℤ_[p]) 1) :=
  Nat.finite_of_card_ne_zero ((residue_card p).trans_ne hp.out.ne_zero)

theorem integer_open : IsOpen (Set.range (algebraMap ℤ_[p] ℚ_[p])) :=
  PadicInt.isOpenEmbedding_coe.isOpen_range

theorem integer_compact : IsCompact (Set.range (algebraMap ℤ_[p] ℚ_[p])) := by
  apply isCompact_range
  exact PadicInt.isOpenEmbedding_coe.continuous

theorem two_unit (h2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  change IsUnit ((2 : ℕ) : ℤ_[p])
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes hp.out Nat.prime_two).mpr h2

/-- Borel Haar measure normalized by the lattice of symmetric p-adic integers. -/
abbrev measure (n : ℕ) : Measure (Sym2 (Fin n) → ℚ_[p]) :=
  normalizedHaar n (integer_open p) (integer_compact p)

theorem volume (n : ℕ) : measure p n (haarLattice ℤ_[p] ℚ_[p] n) = 1 :=
  normalizedHaar_volume n (integer_open p) (integer_compact p)

theorem spectralVar_eq (s : ℂ) : spectralVar (p : ℤ_[p]) s = (p:ℂ)^(-s) := by
  rw [spectralVar, residue_card]

/-- The valuation-theoretic normalization is the reciprocal of the
usual p-adic norm, with both sides extended by zero at zero. -/
theorem inverseNorm_eq (x : ℚ_[p]) :
    inverseNorm (p : ℤ_[p]) ℚ_[p] x = ‖x‖⁻¹ := by
  have hm := inverseNorm_spec ℚ_[p] (PadicInt.irreducible_p (p := p))
  have H (a : ℤ_[p]) : inverseNorm (p : ℤ_[p]) ℚ_[p] (algebraMap ℤ_[p] ℚ_[p] a) =
      ‖algebraMap ℤ_[p] ℚ_[p] a‖⁻¹ := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
      (PadicInt.irreducible_p (p := p))
    have hu' : ‖algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p])‖ = 1 :=
      (PadicInt.norm_coe _).trans (PadicInt.norm_units u)
    have hp' : ‖algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
    rw [hu, map_mul, map_pow, map_mul, map_pow, hm.2.1 _ u.isUnit, hm.2.2,
      residue_card, norm_mul, hu', norm_pow, hp', inv_pow, one_mul, one_mul, inv_inv]
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective ℤ_[p] x
  rw [← he, map_div₀, H, H, norm_div, inv_div, inv_div_inv]

/-- In the lower-right determinant convention the normalized inducing
factor has exponent −s−(n+1)/2 on the ordinary absolute value. -/
theorem centered_eq (ω : ℚ_[p] → ℂ) (n : ℕ) (s : ℂ) {x : ℚ_[p]} (hx : x ≠ 0) :
    centered (p : ℤ_[p]) ω n s x =
      ω x * (‖x‖ : ℂ) ^ (-(s + ((n:ℂ)+1)/2)) := by
  rw [centered, inducing, ite_eq_right hx, inverseNorm_eq, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (norm_nonneg x), Complex.cpow_neg]

/-- A concrete family over ℚ_p with no assumptions on the data other
than primality, odd residue characteristic and positive degree. -/
theorem siegel_equation (h2 : p ≠ 2) {n : ℕ} (hn : 0 < n) :
    ∃ (ψ : AddChar ℚ_[p] ℂ) (ω : ℚ_[p] → ℂ) (D : ℂ[X])
      (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]),
    ConductorZero (p : ℤ_[p]) ψ ∧ TameQuadratic (p : ℤ_[p]) ω ∧
    (∀ x, x ≠ 0 → ω x ^ 2 = 1) ∧ ω (p : ℚ_[p]) = 1 ∧
    D ≠ 0 ∧ P 0 (Fin.last n) = D ∧
    (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval ((p:ℂ)^(-s)) * intertwiningMatrix (p : ℤ_[p]) (measure p n) ω s i j =
        (P i j).eval ((p:ℂ)^(-s))) ∧
    ∀ T : Matrix (Fin n) (Fin n) ℤ_[p], (T+Tᵀ).det ≠ 0 →
      (∀ j, AnalyticOnNhd ℂ
        (fun s => siegelSeries (p : ℤ_[p]) (measure p n) ψ T ω s j) Set.univ) ∧
      (∃ h, PolarBound (p : ℤ_[p]) h T ∧
        PolynomialEquation (p : ℤ_[p]) (measure p n) ψ T ω h D P) ∧
      MeromorphicEquation (p : ℤ_[p]) (measure p n) ψ T ω D := by
  have hπ := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  have hl := haarLattice_measurable n (integer_open p)
  have hv := volume p n
  obtain ⟨ψ,hψ⟩ := exists_conductorZero ℚ_[p] hπ
  obtain ⟨ω,hω,hsq,hpval⟩ := exists_tameQuadratic ℚ_[p] hπ ht
  obtain ⟨D,P,hD,hedge,hM,H⟩ := siegel_functional_equation hl hv hπ ht hω hsq hn
  refine ⟨ψ,ω,D,P,hψ,hω,hsq,hpval,hD,hedge,?_,?_⟩
  · simpa only [spectralVar_eq] using hM
  · intro T hT
    obtain ⟨h,hb⟩ := exists_polarBound hπ hT
    obtain ⟨hpoly,hmer⟩ := H ψ hψ T h hb
    exact ⟨siegelSeries_entire hl hv hπ ht hψ hb hω, ⟨h,hb,hpoly⟩, hmer⟩

end RamifiedSiegelSeries.Local.PadicModel

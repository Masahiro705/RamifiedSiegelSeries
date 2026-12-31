module

public import RamifiedSiegelSeries.SeriesPolynomial
public import RamifiedSiegelSeries.Inducing
public import RamifiedSiegelSeries.StandardConvergence
public import RamifiedSiegelSeries.RankOneMatrix

/-!
# A polynomial in q^(-s) for the centered complex parameter

The shift by (n+1)/2 and the value of the unitary twist at the
uniformizer can be absorbed into the coefficients.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial MeasureTheory

variable {n h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] {m : F → ℝ} {ω : F → ℂ} {T : Matrix (Fin n) (Fin n) O}

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem inducing_uniformizer_inv (hp : Irreducible π) (hm : InverseNorm π m) (n : ℕ) (s : ℂ) :
    (inducing ω m n s (algebraMap O F π))⁻¹ =
      (inducing ω m n 0 (algebraMap O F π))⁻¹ * (Nat.card (Level π 1) : ℂ) ^ (-s) := by
  have hn : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [inducing, ite_eq_right hn, zero_add, hm.2.2, Complex.ofReal_natCast]
  rw [Complex.cpow_add _ _ hq, Complex.cpow_neg, mul_inv, mul_inv, mul_inv]
  ring

variable [MeasurableSpace F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

/-- One polynomial works at every s and for all choices of standard sections. -/
theorem stableSeries_inducing_polynomial [MeasurableAdd F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hb : PolarBound π h T) (hm : InverseNorm π m) (hω : TameQuadratic π ω)
    (t : Fin (n+1)) :
    ∃ P : ℂ[X], P.natDegree ≤ (h+1) * (n-t.val) ∧ X^(n-t.val) ∣ P ∧
      ∀ (s : ℂ) (f : Block n F → ℂ), StandardSection π (inducing ω m n s) t f →
        stableSeries π μ ψ T f = P.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) := by
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := Or.inl ht.dvd
  obtain ⟨P,hd,hdiv,H⟩ := stableSeries_polynomial hl hv hp ht hψ hb he t (ω ∘ algebraMap O F)
  let a := (inducing ω m n 0 (algebraMap O F π))⁻¹
  refine ⟨P.comp (C a * X), ?_, ?_, fun s f hf => ?_⟩
  · rw [natDegree_comp]
    have ha := (natDegree_C_mul_le a X).trans natDegree_X_le
    exact (Nat.mul_le_mul_left _ ha).trans (by simpa [cutoff] using hd)
  · obtain ⟨Q,hQ⟩ := hdiv
    rw [hQ, mul_comp, pow_comp, X_comp, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [H _ f (hω.inducing_tame hp hm n s) (fun _ hu => inducing_unit hm n s hu) hf,
      inducing_uniformizer_inv hp hm, eval_comp, eval_mul, eval_C, eval_X]

/-- Agreement with the original integral in the sufficient half-plane of
absolute convergence. -/
theorem stableSeries_inducing_eq_integral [MeasurableAdd₂ F] [MeasurableMul₂ F]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hm : InverseNorm π m)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    {t : Fin (n+1)} {s : ℂ} {f : Block n F → ℂ} (hf : StandardSection π (inducing ω m n s) t f)
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) (T : Matrix (Fin n) (Fin n) O) :
    stableSeries π μ ψ T f = ramifiedSeries μ ψ T f :=
  stableSeries_eq_integral hl hp (hf.integrable hl hv hp
    (hω.inducing_tame hp hm n s).unitParameter (hω.inducing_absolute hp hm hsq hr) hψ T)

end RamifiedSiegelSeries.Local

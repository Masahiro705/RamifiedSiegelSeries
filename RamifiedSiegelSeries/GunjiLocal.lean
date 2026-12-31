module

public import RamifiedSiegelSeries.GunjiReflection
public import RamifiedSiegelSeries.ExplicitEquation
public import RamifiedSiegelSeries.Uncentered
public import RamifiedSiegelSeries.SiegelEquation

/-!
# The local intertwining integral in Gunji's eigenbasis

We use the full exponent σ of the inducing character. Its reflection is
n+1−σ, so the two triangular matrices have arguments q^σ and q^(n+1−σ).
On the half-plane of absolute convergence the auxiliary spectrum is
simple. The integral in the corresponding two bases has support on the
antidiagonal.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Gunji

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
    {π : O} [Finite (Level π 1)] {σ : ℂ}

def gunjiX (π : O) [Finite (Level π 1)] (σ : ℂ) : ℂ :=
  (Nat.card (Level π 1) : ℂ) ^ σ

theorem gunjiX_ne_zero (π : O) [Finite (Level π 1)] (σ : ℂ) : gunjiX π σ ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

theorem gunjiX_sq (π : O) [Finite (Level π 1)] (σ : ℂ) (n : ℕ) :
    (gunjiX π σ)^2 = (Nat.card (Level π 1) : ℂ)^(n+1) * spectralU π (center n σ) := by
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [gunjiX,sq,← Complex.cpow_add _ _ hq,spectralU_eq_cpow,← Complex.cpow_natCast _ (n+1),
    ← Complex.cpow_add _ _ hq,center,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem gunjiX_reflect (π : O) [Finite (Level π 1)] (σ : ℂ) (n : ℕ) :
    gunjiX π (n+1-σ) = (Nat.card (Level π 1) : ℂ)^(n+1) / gunjiX π σ := by
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [gunjiX,gunjiX,Complex.cpow_sub _ _ hq,← Complex.cpow_natCast _ (n+1),
    Nat.cast_add,Nat.cast_one]

private theorem center_bound (hσ : (n:ℝ)*(n+1)/2 < σ.re) :
    (n:ℝ)*(n+1)/2 < (center n σ).re + ((n:ℝ)+1)/2 := by
  simpa [center] using hσ

theorem gunji_simple (hm : 1 < Nat.card (Level π 1))
    (hσ : (n:ℝ)*(n+1)/2 < σ.re) :
    Simple (Nat.card (Level π 1) : ℂ) (gunjiX π σ) n := by
  let m := Nat.card (Level π 1)
  have hq : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : Good (m:ℂ) := by simpa using good_of_real hq
  intro i j hij hj
  apply d_ne hp hij
  have hb : (i:ℝ)+j+1 ≤ (n:ℝ)*(n+1) := by
    exact_mod_cast (show i+j+1 ≤ n*(n+1) by nlinarith)
  have hl : ‖(m:ℂ)^(i+j+1)‖ < ‖(gunjiX π σ)^2‖ := by
    rw [gunjiX, sq ((Nat.card (Level π 1):ℂ)^σ),← Complex.cpow_add _ _
      (show (Nat.card (Level π 1):ℂ) ≠ 0 from hp.1),norm_pow,Complex.norm_natCast,
      ← Complex.ofReal_natCast (Nat.card (Level π 1)),
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt hq
    push_cast
    rw [Complex.add_re]
    linarith
  exact fun h => hl.ne (congrArg norm h.symm)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))
    (hσ : (n:ℝ)*(n+1)/2 < σ.re)

omit [Finite (Level π 1)] [IsDomain O] [IsDiscreteValuationRing O] in
private theorem good_card (hm : 1 < Nat.card (Level π 1)) : Good (Nat.card (Level π 1) : ℂ) := by
  simpa using good_of_real (show 1 < (Nat.card (Level π 1) : ℝ) by exact_mod_cast hm)

include hl hv hp ht hω hsq hβ hσ

theorem intertwiningMatrix_gunji_D :
    let q : ℂ := Nat.card (Level π 1)
    let X := gunjiX π σ
    let Y := gunjiX π (n+1-σ)
    let A := intertwiningMatrix π μ ω (center n σ)
    (D q Y (ω (-1)) n)ᵀ * A = (q^(n+1)/X^2) • (A * (D q X (ω (-1)) n)ᵀ) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < (Nat.card (Level π 1) : ℝ) := by exact_mod_cast hm
  have hβ' : β^2 = ω (-1)/((Nat.card (Level π 1) : ℝ):ℂ) := by simpa using hβ
  have hb : β ≠ 0 := fun he => div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by rw [← hβ,he]; simp)
  have hx : (gunjiX π σ)^2 = ((Nat.card (Level π 1) : ℝ):ℂ)^(n+1) *
      spectralU π (center n σ) := by simpa using gunjiX_sq π σ n
  have hs := center_bound hσ
  have h := raw_D_transfer hq hb hβ' (spectralU_ne_zero π (center n σ)) hx
    (by simpa only [spectralU,spectralVar,Complex.ofReal_natCast] using spectral_regular hm hs)
    (fun j => by simpa only [spectralU,spectralVar,Complex.ofReal_natCast]
      using spectral_denominator hm hs j)
  have he : (Nat.card (Level π 1) : ℂ)^(n+1) / (gunjiX π σ)^2 =
      (spectralU π (center n σ))⁻¹ := by
    have := (good_card hm).1
    rw [gunjiX_sq]
    field_simp
  dsimp only
  rw [intertwiningMatrix_raw hl hv hp ht hω hsq hβ hs,gunjiX_reflect,he]
  simpa only [Complex.ofReal_natCast] using h

/-- The local integral intertwines the two quadratic U(p) operators. -/
theorem intertwiningMatrix_gunji :
    let q : ℂ := Nat.card (Level π 1)
    let X := gunjiX π σ
    let Y := gunjiX π (n+1-σ)
    let A := intertwiningMatrix π μ ω (center n σ)
    (Gunji.M q Y (ω (-1)) n)ᵀ * A = (q^τ n/X^n) • (A * (Gunji.M q X (ω (-1)) n)ᵀ) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  exact Gunji.transfer (good_card hm) (gunjiX_ne_zero π σ) (gunjiX_reflect π σ n)
    (gunji_simple hm hσ) (intertwiningMatrix_gunji_D hl hv hp ht hω hsq hβ hσ)

/-- In the triangular eigenbases the integral can only couple reflected indices. -/
theorem intertwiningMatrix_gunji_antidiagonal (i j : Fin (n+1)) (hne : i.rev ≠ j) :
    ((C (Nat.card (Level π 1) : ℂ) (gunjiX π (n+1-σ)) (ω (-1)) n)ᵀ *
      intertwiningMatrix π μ ω (center n σ) *
      (B (Nat.card (Level π 1) : ℂ) (gunjiX π σ) (ω (-1)) n)ᵀ) i j = 0 := by
  let q : ℂ := Nat.card (Level π 1)
  let X := gunjiX π σ
  let Y := gunjiX π (n+1-σ)
  let χ := ω (-1)
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : q ≠ 0 := (good_card hm).1
  have hx : X ≠ 0 := gunjiX_ne_zero π σ
  have hy : Y = q^(n+1)/X := gunjiX_reflect π σ n
  have hs : Simple q X n := gunji_simple hm hσ
  have hs' := simple_reflect hq hx hy hs
  have hL : Δ q Y n * (C q Y χ n)ᵀ = (C q Y χ n)ᵀ * (D q Y χ n)ᵀ := by
    simpa [Δ] using congrArg Matrix.transpose (D_mul_C χ hs').symm
  have hR : (D q X χ n)ᵀ * (B q X χ n)ᵀ = (B q X χ n)ᵀ * Δ q X n := by
    simpa [Δ] using congrArg Matrix.transpose (B_mul_D χ hs)
  exact antidiagonal hq hx hy hs
    (transport hL (intertwiningMatrix_gunji_D hl hv hp ht hω hsq hβ hσ) hR) i j hne

end RamifiedSiegelSeries.Local

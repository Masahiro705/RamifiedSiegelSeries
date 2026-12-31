module

public import RamifiedSiegelSeries.GunjiLocal
public import RamifiedSiegelSeries.GunjiExplicit

/-!
# Comparison of the two bases for the local integral

The triangular bases at the two arguments of the reflection identify
the integral with an antidiagonal matrix. We compare this matrix with
the diagonal shifted-factorial formula and compute the normalization in
cusp coordinates. This uses the original half-plane of convergence even
in ranks zero and one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix Gunji

namespace Gunji

private theorem small_reflection {n : ℕ} {q : ℝ} {X Y χ β u : ℂ}
    (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q) (hu : u ≠ 0)
    (hX : X^2 = (q:ℂ)^(n+1)*u) (hx : X ≠ 0) (hy : Y = (q:ℂ)^(n+1)/X)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0)
    (hs : Regular q X n) (hn : n ≤ 1) :
    (rawMatrix q u β n)ᵀ = gamma q X β n • reflection q Y X χ β n := by
  have hp := good_of_real hq
  have hs' := (hs.reflect hp.1 hx hy).simple hp
  have ho := channel_off hq hb hβ hu hX hx hy hr hden (hs.simple hp)
  apply raw_cusp_of_channel (hs.simple hp) hs'
  apply channel_normalize hq hb hu hr hs ho
  · intro i j hij
    have h := channel_recurrence
      (channel_commute (hs.simple hp) hs' (J q β n) (J_raw hq hb hu hr)) ho i j
    rwa [J_upper (hs.simple hp) hij,
      J_lower hs' (show j.rev.val+1 = i.rev.val by simp only [Fin.val_rev]; omega)] at h
  · intro i hi
    have hn' : n = 1 := by omega
    have hi' : i = 0 := by omega
    subst n i
    simp [rise,gamma]
    field_simp

end Gunji

namespace Local
open MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
    {π : O} [Finite (Level π 1)] {σ : ℂ}

private theorem gunjiX_gap (hm : 1 < Nat.card (Level π 1))
    (hσ : (n:ℝ)*(n+1)/2 < σ.re) (k : ℕ) (hk : k ≤ n*(n+1)) :
    (gunjiX π σ)^2 ≠ (Nat.card (Level π 1) : ℂ)^k := by
  let m := Nat.card (Level π 1)
  have hq : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hl : ‖(m:ℂ)^k‖ < ‖(gunjiX π σ)^2‖ := by
    rw [gunjiX,sq ((Nat.card (Level π 1):ℂ)^σ),← Complex.cpow_add _ _
      (show (Nat.card (Level π 1):ℂ) ≠ 0 from hp),norm_pow,Complex.norm_natCast,
      ← Complex.ofReal_natCast (Nat.card (Level π 1)),
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt hq
    rw [Complex.add_re]
    linarith [show (k:ℝ) ≤ (n:ℝ)*(n+1) by exact_mod_cast hk]
  exact fun h => hl.ne (congrArg norm h.symm)

private theorem gunji_center_bound (hσ : (n:ℝ)*(n+1)/2 < σ.re) :
    (n:ℝ)*(n+1)/2 < (center n σ).re + ((n:ℝ)+1)/2 := by
  simpa [center] using hσ

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))
    (hσ : (n:ℝ)*(n+1)/2 < σ.re)

include hl hv hp ht hω hsq hβ hσ

/-- Insert the q-Krawtchouk eigenbasis between the triangular bases on
both sides of the integral. The left hand side has antidiagonal support. -/
theorem intertwiningMatrix_gunji_krawtchouk :
    let q : ℝ := Nat.card (Level π 1)
    let u := spectralU π (center n σ)
    let L := (C q (gunjiX π (n+1-σ)) (ω (-1)) n)ᵀ
    let R := (B q (gunjiX π σ) (ω (-1)) n)ᵀ
    let K := fullK q β n
    L * intertwiningMatrix π μ ω (center n σ) * R =
      (L * K) * diagonal (fun j : Fin (n+1) => β^n * fullLambdaZero q u n * fullRatio q u n j) *
      (K⁻¹ * R) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  let q : ℝ := Nat.card (Level π 1)
  have hq : 1 < q := by unfold q; exact_mod_cast hm
  have hb : β ≠ 0 := fun he => div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by rw [← hβ,he]; simp)
  have hK := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (fullK_isUnit hq hb n))
  have hd := intertwiningMatrix_diagonalization hl hv hp ht hω hsq hβ (gunji_center_bound hσ)
  dsimp only at hd ⊢
  rw [← hd]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fullK q β n),hK,Matrix.one_mul,
    ← Matrix.mul_assoc (fullK q β n),hK,Matrix.one_mul]

/-- In cusp coordinates the transpose of the local integral is the
triangular reflection multiplied by the rank-n normalization. -/
theorem intertwiningMatrix_gunji_reflection :
    let q : ℂ := Nat.card (Level π 1)
    let X := gunjiX π σ
    let Y := gunjiX π (n+1-σ)
    (intertwiningMatrix π μ ω (center n σ))ᵀ =
      Gunji.gamma q X β n • reflection q Y X (ω (-1)) β n := by
  let q : ℝ := Nat.card (Level π 1)
  let u := spectralU π (center n σ)
  let X := gunjiX π σ
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < q := by unfold q; exact_mod_cast hm
  have hb : β ≠ 0 := fun he => div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by rw [← hβ,he]; simp)
  have hβ' : β^2 = ω (-1)/(q:ℂ) := by simpa [q] using hβ
  have hu : u ≠ 0 := spectralU_ne_zero _ _
  have hX : X^2 = (q:ℂ)^(n+1)*u := by simpa [q] using gunjiX_sq π σ n
  have hx : X ≠ 0 := gunjiX_ne_zero _ _
  have hy : gunjiX π (n+1-σ) = (q:ℂ)^(n+1)/X := by simpa [q] using gunjiX_reflect π σ n
  have hs := gunji_center_bound hσ
  have hr : Full.Regular q (u*q/(q:ℂ)^n) n := by
    simpa only [q,u,spectralU,spectralVar,Complex.ofReal_natCast] using spectral_regular hm hs
  have hd (j : Fin (n+1)) : cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j.val ≠ 0 := by
    simpa only [q,u,spectralU,spectralVar,Complex.ofReal_natCast] using spectral_denominator hm hs j
  have hg (k : ℕ) (hk : k ≤ n*(n+1)) : X^2 ≠ (q:ℂ)^k := by
    simpa only [q,Complex.ofReal_natCast] using gunjiX_gap hm hσ k hk
  have he : (rawMatrix q u β n)ᵀ =
      Gunji.gamma q X β n • reflection q (gunjiX π (n+1-σ)) X (ω (-1)) β n := by
    by_cases hn : n ≤ 1
    · exact Gunji.small_reflection hq hb hβ' hu hX hx hy hr hd
        (fun k _ hk => hg k (by nlinarith)) hn
    exact raw_reflection hq hb hβ' hu hX hx hy hr hd (fun k hk => hg k (by nlinarith))
  dsimp only
  rw [intertwiningMatrix_raw hl hv hp ht hω hsq hβ hs]
  simpa only [q,Complex.ofReal_natCast] using he

end Local
end RamifiedSiegelSeries

module

public import RamifiedSiegelSeries.GunjiNormalize
public import RamifiedSiegelSeries.GunjiAdjacency
public import RamifiedSiegelSeries.GunjiGamma

/-! # The exact factor between the two reflection matrices -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {n : ℕ} {q : ℝ} {X χ β u : ℂ}

variable {Y : ℂ}

theorem channel_eq (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : X^2 = (q:ℂ)^(n+1)*u) (hx : X ≠ 0) (hy : Y = (q:ℂ)^(n+1)/X)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0)
    (h : ∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ (q:ℂ)^k) :
    channel q X Y χ β u n = gamma q X β n • reversal q Y X β n := by
  have hp := good_of_real hq
  have hreg : Regular q X n := fun k _ hk ↦ h k (by omega)
  have hs := hreg.simple hp
  have hs' := simple_reflect hp.1 hx hy hs
  have hoff := channel_off (χ := χ) hq hb hβ hu hX hx hy hr hden hs
  refine channel_normalize hq hb hu hr hreg hoff ?_ (fun _ hi ↦ rise_gamma hp hx hy hb hβ h hi)
  intro i j hij
  have hji : j.rev.val+1 = i.rev.val := by simp only [Fin.val_rev]; omega
  have he := channel_recurrence
    (channel_commute hs hs' (J q β n) (J_raw hq hb hu hr)) hoff i j
  rw [J_upper hs hij,J_lower hs' hji] at he
  exact he

/-- In the cusp convention one transposes the local intertwiner. After
normalization at the upper right corner its matrix is Gunji's reflection
from Y to X, with the common scalar γₙ(X). -/
theorem raw_reflection (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : X^2 = (q:ℂ)^(n+1)*u) (hx : X ≠ 0) (hy : Y = (q:ℂ)^(n+1)/X)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0)
    (h : ∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ (q:ℂ)^k) :
    (rawMatrix q u β n)ᵀ = gamma q X β n • reflection q Y X χ β n := by
  have hp := good_of_real hq
  have hreg : Regular q X n := fun k _ hk ↦ h k (by omega)
  exact raw_cusp_of_channel (hreg.simple hp) (simple_reflect hp.1 hx hy (hreg.simple hp))
    (channel_eq hq hb hβ hu hX hx hy hr hden h)

/-- An equality of shifted-factorial and triangular product formulas,
without reference to a choice of local field. -/
theorem krawtchouk_reflection (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : X^2 = (q:ℂ)^(n+1)*u) (hx : X ≠ 0) (hy : Y = (q:ℂ)^(n+1)/X)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0)
    (h : ∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ (q:ℂ)^k) :
    (fullK q β n)⁻¹ * (gamma q X β n • (reflection q Y X χ β n)ᵀ) * fullK q β n =
      diagonal (fun j : Fin (n+1) ↦ β^n * fullLambdaZero q u n * fullRatio q u n j) := by
  rw [← transpose_smul,← raw_reflection hq hb hβ hu hX hx hy hr hden h,transpose_transpose]
  exact raw_diagonalization_poch hq hb hu hr hden

end RamifiedSiegelSeries.Gunji

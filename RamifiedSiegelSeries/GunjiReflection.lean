module

public import RamifiedSiegelSeries.GunjiTridiagonal
public import RamifiedSiegelSeries.GunjiRatio
public import RamifiedSiegelSeries.GunjiUpTransfer

/-! # Reflection of the quadratic U(p) matrix via q-Krawtchouk columns -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {n : ℕ} {q : ℝ} {X χ β u : ℂ}

theorem good_of_real (hq : 1 < q) : Good (q:ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne',fun k hk ↦ ?_⟩
  exact_mod_cast (one_lt_pow₀ hq hk.ne').ne'

theorem spectral_transfer (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : X^2 = (q:ℂ)^(n+1)*u)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0) :
    spectralD q ((q:ℂ)^(n+1)/X) χ β n *
      diagonal (fun j : Fin (n+1) ↦ β^n * fullEval q u n j) =
    u⁻¹ • (diagonal (fun j : Fin (n+1) ↦ β^n * fullEval q u n j) *
      spectralD q X χ β n) := by
  have hn := (good_of_real hq).1
  have hY : ((q:ℂ)^(n+1)/X)^2 = (q:ℂ)^(n+1)*u⁻¹ := by
    rw [div_pow,hX]; field_simp
  ext i j
  rw [Matrix.mul_diagonal, Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,
    spectralD_tridiagonal hq hb hβ hX,spectralD_tridiagonal hq hb hβ hY]
  split
  next h => subst i; field_simp; ring
  next _ =>
    split
    next h =>
      simp only [h]
      have he := eval_step hq hu (show j.val < n by omega) hden
      field_simp
      linear_combination -coord q β i j * he
    next _ =>
      split
      next h =>
        simp only [h]
        have he := eval_reverse hq hu (show i.val < n by omega) hden
        field_simp
        linear_combination -coord q β i j * he
      next _ => simp

private theorem unconjugate {S T A K : Square n} {z : ℂ} (hk : IsUnit K)
    (h : (K⁻¹ * S * K) * (K⁻¹ * A * K) = z • ((K⁻¹ * A * K) * (K⁻¹ * T * K))) :
    S * A = z • (A * T) := by
  have hi := Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det _).mp hk)
  have he := congrArg (fun M ↦ K * M * K⁻¹) h
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] at he
  simp only [← Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_one] at he
  simpa only [Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_one] using he

theorem raw_D_transfer (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : X^2 = (q:ℂ)^(n+1)*u)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0) :
    (D q ((q:ℂ)^(n+1)/X) χ n)ᵀ * rawMatrix q u β n =
      u⁻¹ • (rawMatrix q u β n * (D q X χ n)ᵀ) := by
  apply unconjugate (fullK_isUnit hq hb n)
  rw [raw_diagonalization hq hb hu hr]
  exact spectral_transfer hq hb hβ hu hX hden

/-- The full intertwiner exchanges Gunji's two triangular operators at
reflected arguments. The transpose converts the cusp convention to
operators acting on column vectors of section coefficients. -/
theorem raw_transfer (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : X^2 = (q:ℂ)^(n+1)*u) (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0)
    (hs : Simple q X n) :
    (M q ((q:ℂ)^(n+1)/X) χ n)ᵀ * rawMatrix q u β n =
      ((q:ℂ)^τ n / X^n) • (rawMatrix q u β n * (M q X χ n)ᵀ) := by
  have hp := good_of_real hq
  have hx : X ≠ 0 := fun he ↦ (mul_ne_zero (pow_ne_zero _ hp.1) hu)
    (by rw [← hX,he]; norm_num)
  apply transfer hp hx rfl hs
  rw [hX,show (q:ℂ)^(n+1)/((q:ℂ)^(n+1)*u) = u⁻¹ by have := hp.1; field_simp]
  exact raw_D_transfer hq hb hβ hu hX hr hden

end RamifiedSiegelSeries.Gunji

module

public import RamifiedSiegelSeries.SymplecticAction
public import RamifiedSiegelSeries.SchrodingerSchur

/-!
# The scalar of the Weyl element

Covariance determines the negative Fourier transform up to a scalar c.
The relations w⁴ = 1 and (w⁻¹u(I))³ = 1 give c⁴ = 1 and c³ = γⁿ,
respectively. Thus c = (γⁿ)⁻¹ for every nondegenerate symmetric pairing.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix Local Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}

local notation "L" => ((Fin n → V) → ℂ)
local notation "G" => (L ≃ₗ[ℂ] L)

/-- A linear equivalence using both signs in Fourier inversion. -/
def fourierEquiv (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (hψ : ψ ≠ 0) (n : ℕ) : ((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ) where
  toFun := fourier B ψ
  invFun := fourierPlus B ψ
  left_inv f := (fourier_inversion hs hp hψ f).2
  right_inv f := (fourier_inversion hs hp hψ f).1
  map_add' f g := by funext x; simp [fourier, add_mul, sum_add_distrib, mul_add]
  map_smul' c f := by funext x; simp [fourier, mul_assoc, ← mul_sum]; rw [mul_left_comm]

theorem fourier_square (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (hψ : ψ ≠ 0) (f : L) (x : Fin n → V) : fourier B ψ (fourier B ψ f) x = f (-x) := by
  have he : fourier B ψ (fourier B ψ f) x = fourierPlus B ψ (fourier B ψ f) (-x) := by
    simp only [fourierPlus, tuplePair_neg_left]
    rfl
  rw [he, (fourier_inversion hs hp hψ f).2]

/-- When the upper unipotents act by the prescribed quadratic phases, the
Weyl operator is forced, including for the field with three elements. -/
theorem weil_weyl_of_upper
    (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip) (h2 : (2:K) ≠ 0)
    (hψ : ψ ≠ 0) (ρ : symplecticGroup (Fin n) K →* G)
    (hρ : ∀ g, Implements ψ (symplecticAction hs n g) (ρ g))
    (hu : ∀ (S : Sym n K) f, ρ (spUpper S) f = unipotent B ψ S f) (f : L) :
    ρ (spWeyl n K) f = (weilGamma B ψ ^ n)⁻¹ • fourier B ψ f := by
  let w := spWeyl n K
  let u := spUpper (⟨1, Matrix.isSymm_one⟩ : Sym n K)
  have hF : Implements ψ (symplecticAction hs n w) (fourierEquiv hs hp hψ n) := by
    intro a v
    rw [symplecticAction_weyl hs]
    exact fourier_covariance hs h2 ψ a v
  obtain ⟨c,hc⟩ := Implements.scalar hp hψ (hρ w) hF
  have hplus (v : L) : fourierPlus B ψ v = c • ρ w⁻¹ v := by
    have hh := congrArg (ρ w⁻¹) (hc (fourierPlus B ψ v))
    change ρ w⁻¹ (ρ w (fourierPlus B ψ v)) = ρ w⁻¹ (c • fourier B ψ (fourierPlus B ψ v)) at hh
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, map_smul,
      (fourier_inversion hs hp hψ v).1] at hh
  have hplus' (v : L) : fourierPlus B ψ (chirp B ψ v) = c • ρ (w⁻¹ * u) v := by
    rw [hplus, map_mul, mul_apply_eq_comp, hu, chirp_eq_unipotent]
  have h4 : c^4 = 1 := by
    have he : ((ρ w)^4) (1 : L) = (1 : L) := by
      rw [← map_pow, spWeyl_four, map_one ρ]
      rfl
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, hc, map_smul, smul_smul] at he
    have h := congrFun he 0
    change (c * (c * (c * c))) *
      fourier B ψ (fourier B ψ (fourier B ψ (fourier B ψ (1:L)))) 0 = 1 at h
    rw [fourier_square hs hp hψ, fourier_square hs hp hψ] at h
    simpa [pow_succ, mul_assoc] using h
  have h3 : c^3 = weilGamma B ψ ^ n := by
    have h := fourier_chirp_cube hs h2 hp hψ (1 : L)
    simp only [hplus', map_smul, smul_smul, ← mul_apply_eq_comp, ← map_mul] at h
    rw [show w⁻¹ * u * (w⁻¹ * u * (w⁻¹ * u)) = 1 by
      rw [← mul_assoc, ← sq, ← pow_succ]; exact spWeyl_upper_cube n K, map_one ρ] at h
    simpa [pow_succ, mul_assoc] using congrFun h 0
  have hγ : c = (weilGamma B ψ ^ n)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← h3, ← pow_succ, h4]
  rw [← hγ]
  exact hc f

end RamifiedSiegelSeries.FiniteFourier

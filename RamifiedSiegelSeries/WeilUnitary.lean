module

public import RamifiedSiegelSeries.WeilRepresentation

/-!
# Unitarity in counting measure

A Heisenberg intertwiner pulls the ordinary Hermitian form back to an
invariant form. Its Gram operator is scalar by the pointwise commutant
calculation. Finite order forces that nonnegative scalar to be one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix Finset
open scoped ComplexConjugate Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}

local notation "W" => (Fin n → V)
local notation "L" => (W → ℂ)
local notation "G" => (L ≃ₗ[ℂ] L)

/-- Counting-measure Hermitian form, linear in the first entry. -/
def countingForm (f u : L) : ℂ := ∑ x, f x * conj (u x)

omit [AddCommGroup V] in
theorem countingForm_self (f : L) : countingForm f f = ((∑ x, ‖f x‖^2 : ℝ) : ℂ) := by
  simp only [countingForm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

theorem schrodinger_unitary (ψ : AddChar K ℂ) (a : Heis B n) (f u : L) :
    countingForm (schrodinger ψ a f) (schrodinger ψ a u) = countingForm f u := by
  refine Fintype.sum_equiv (Equiv.addRight a.r) _ _ fun x => ?_
  rw [schrodinger_apply, schrodinger_apply, map_mul, mul_mul_mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow, Complex.ofReal_one, one_mul]
  rfl

private def gramOperator (U₀ : G) : Module.End ℂ L where
  toFun f x := countingForm (U₀ f) (U₀ (point x))
  map_add' f u := by funext x; simp [countingForm, add_mul, sum_add_distrib]
  map_smul' c f := by funext x; simp [countingForm, mul_assoc, mul_sum]

omit [AddCommGroup V] in
private theorem gramOperator_spec (U₀ : G) (f u : L) :
    countingForm (gramOperator U₀ f) u = countingForm (U₀ f) (U₀ u) := by
  have h : u = ∑ y, u y • point y := by funext x; simp [point]
  conv_rhs => arg 2; rw [h, map_sum]
  change ∑ x, countingForm (U₀ f) (U₀ (point x)) * conj (u x) = _
  simp only [countingForm, sum_mul, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_assoc, mul_comm (conj _)]

variable {g : MulAut (Heis B n)} {U₀ : ((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)}

private theorem gramOperator_commutes (h2 : (2:K) ≠ 0) (hT : Implements ψ g U₀)
    (a : Heis B n) (f : L) :
    gramOperator U₀ (schrodinger ψ a f) = schrodinger ψ a (gramOperator U₀ f) := by
  have he (u : L) :
      countingForm (gramOperator U₀ (schrodinger ψ a f)) (schrodinger ψ a u) =
      countingForm (schrodinger ψ a (gramOperator U₀ f)) (schrodinger ψ a u) := by
    rw [gramOperator_spec, hT, hT, schrodinger_unitary, schrodinger_unitary, gramOperator_spec]
  funext x
  have hi : schrodinger ψ a (schrodinger ψ a⁻¹ (point x)) = point x := by
    change rho h2 ψ a (rho h2 ψ a⁻¹ (point x)) = _
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  specialize he (schrodinger ψ a⁻¹ (point x))
  rw [hi] at he
  simpa [countingForm, point] using he

/-- Every implementer of finite order preserves the Hermitian form. -/
theorem Implements.unitary (hp : Function.Surjective B.flip) (h2 : (2:K) ≠ 0)
    (hψ : ψ ≠ 0) (hT : Implements ψ g U₀) (ho : IsOfFinOrder U₀) (f u : L) :
    countingForm (U₀ f) (U₀ u) = countingForm f u := by
  obtain ⟨c,hc⟩ := schrodinger_commutant hp hψ (gramOperator U₀) (gramOperator_commutes h2 hT)
  have h (v w : L) : countingForm (U₀ v) (U₀ w) = c * countingForm v w := by
    rw [← gramOperator_spec, hc]
    simp [countingForm, mul_sum, mul_assoc]
  have hpow (k : ℕ) (v w : L) : countingForm ((U₀^k) v) ((U₀^k) w) = c^k * countingForm v w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih, ← mul_assoc, ← pow_succ']
  obtain ⟨r,hr,he⟩ := ho.exists_pow_eq_one
  have hz : countingForm (point (0:W)) (point 0) = 1 := by simp [countingForm, point]
  have hc1 := hpow r (point 0) (point 0)
  rw [he] at hc1
  change countingForm (point (0:W)) (point 0) = c^r * countingForm (point (0:W)) (point 0) at hc1
  rw [hz, mul_one] at hc1
  have hc0 := h (point 0) (point 0)
  rw [hz, mul_one, countingForm_self] at hc0
  have hc' : c = 1 := by
    let d : ℝ := ∑ x, ‖U₀ (point 0) x‖^2
    have hd : 0 ≤ d := sum_nonneg fun _ _ => sq_nonneg _
    rw [← hc0] at hc1 ⊢
    have h1 : d ^ r = (1:ℝ) ^ r := by rw [one_pow]; exact_mod_cast hc1.symm
    exact_mod_cast (pow_left_inj₀ hd zero_le_one hr.ne').mp h1
  rw [h, hc', one_mul]

/-- The full symplectic group acts unitarily on the tuple space. -/
theorem weil_unitary (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (g : symplecticGroup (Fin n) K) (f : L) :
    (∑ x, ‖weilRepresentation hs hp h2 hψ n g f x‖^2) = ∑ x, ‖f x‖^2 := by
  have ho : IsOfFinOrder (weilRepresentation hs hp h2 hψ n g) := by
    obtain ⟨r,hr,he⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,by rw [← map_pow,he,map_one]⟩
  have h := Implements.unitary hp h2 hψ (weilRepresentation_spec hs hp h2 hψ g).covariance ho f f
  rw [countingForm_self, countingForm_self] at h
  exact Complex.ofReal_injective h

end RamifiedSiegelSeries.FiniteFourier

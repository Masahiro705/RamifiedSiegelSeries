module

public import RamifiedSiegelSeries.Heisenberg

/-!
# Fourier inversion and the cubic relation in the finite Schrödinger model

The negative transform is exactly the one used in the double compression.
We compute both compositions on all tuple functions. The quadratic phase
and positive transform have cube equal to the n-th power of the normalized
one-column Gauss sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}

def halfNorm (B : V →ₗ[K] V →ₗ[K] K) (x : Fin n → V) : K := tuplePair B x x / 2

theorem halfNorm_add (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0) (x y : Fin n → V) :
    halfNorm B (x+y) = halfNorm B x + halfNorm B y + tuplePair B x y := by
  simp only [halfNorm, tuplePair_add_left, tuplePair_add_right, tuplePair_symm hs y x]
  field_simp
  ring

/-- Multiplication by the phase of the upper unipotent with parameter I. -/
def chirp (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ) (f : (Fin n → V) → ℂ)
    (x : Fin n → V) : ℂ := ψ (halfNorm B x) * f x

private theorem double_sum {W : Type*} [Fintype W] (c : ℂ) (p : W → ℂ)
    (k : W → W → ℂ) (f : W → ℂ) :
    c * (∑ y, (c * ∑ z, f z * k y z) * p y) =
      c^2 * ∑ z, f z * ∑ y, p y * k y z := by
  simp_rw [mul_assoc c, ← mul_sum _ _ c, sum_mul]
  rw [sum_comm, ← mul_assoc, sq]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

variable [Fintype K] [Fintype V]

local notation "c₁" => ((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ finrank K V)
local notation "N" => (Fintype.card (Fin n → V) : ℂ)

/-- The positive-sign transform with the same normalization as `fourier`. -/
def fourierPlus (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ) (f : (Fin n → V) → ℂ)
    (x : Fin n → V) : ℂ :=
  c₁ ^ n * ∑ y, f y * ψ (tuplePair B x y)

private theorem normalization (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [Fintype K] [Fintype V] (n : ℕ) :
    (((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ finrank K V) ^ n)^2 *
      (Fintype.card (Fin n → V) : ℂ) = 1 := by
  rw [Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := K) (V := V),
    Nat.cast_pow, Nat.cast_pow, pow_right_comm _ n, pow_right_comm _ (finrank K V),
    inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast,
    inv_pow, inv_pow, inv_mul_cancel₀]
  exact pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Both signs of Fourier inversion for the tuple pairing. -/
theorem fourier_inversion (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (hψ : ψ ≠ 0) (f : (Fin n → V) → ℂ) :
    fourier B ψ (fourierPlus B ψ f) = f ∧ fourierPlus B ψ (fourier B ψ f) = f := by
  have hneg (x z : Fin n → V) :
      (∑ y, ψ (-tuplePair B x y) * ψ (tuplePair B y z)) = if z=x then N else 0 := by
    simp only [tuplePair_symm hs _ z, ← AddChar.map_add_eq_mul, ← tuplePair_neg_left,
      ← tuplePair_add_left, tuple_orthogonality hp hψ, neg_add_eq_sub, sub_eq_zero]
  have hpos (x z : Fin n → V) :
      (∑ y, ψ (tuplePair B x y) * ψ (-tuplePair B y z)) = if z=x then N else 0 := by
    simp only [tuplePair_symm hs _ z, ← AddChar.map_add_eq_mul, ← tuplePair_neg_left,
      ← tuplePair_add_left, tuple_orthogonality hp hψ, ← sub_eq_add_neg, sub_eq_zero,
      eq_comm (a := x)]
  constructor
  · funext x
    change c₁^n * (∑ y, fourierPlus B ψ f y * ψ (-tuplePair B x y)) = _
    unfold fourierPlus
    rw [double_sum _ _ (fun y z => ψ (tuplePair B y z)) f]
    simp only [hneg, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [mul_left_comm, normalization K V n, mul_one]
  · funext x
    change c₁^n * (∑ y, (c₁^n * ∑ z, f z * ψ (-tuplePair B y z)) * ψ (tuplePair B x y)) = _
    rw [double_sum _ _ (fun y z => ψ (-tuplePair B y z)) f]
    simp only [hpos, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [mul_left_comm, normalization K V n, mul_one]

/-- Normalized Gauss sum on a single column. -/
def weilGamma (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ) : ℂ :=
  c₁ * ∑ v, ψ (B v v / 2)

private theorem gauss_columns (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ) (n : ℕ) :
    c₁ ^ n * (∑ y : Fin n → V, ψ (halfNorm B y)) = weilGamma B ψ ^ n := by
  have hh (y : Fin n → V) (s : Finset (Fin n)) :
      ψ (∑ i ∈ s, B (y i) (y i)/2) = ∏ i ∈ s, ψ (B (y i) (y i)/2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih => rw [sum_insert ht,prod_insert ht,AddChar.map_add_eq_mul,ih]
  simp only [halfNorm, tuplePair, sum_div, hh, weilGamma, mul_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : V) => ψ (B v v / 2)), prod_const,
    card_univ, Fintype.card_fin]

omit [Fintype K] in
private theorem gauss_shift (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0)
    (ψ : AddChar K ℂ) (x z : Fin n → V) :
    (∑ y, ψ (halfNorm B y) * ψ (tuplePair B x y) * ψ (tuplePair B y z)) =
      ψ (-halfNorm B (x+z)) * ∑ y : Fin n → V, ψ (halfNorm B y) := by
  rw [← Equiv.sum_comp (Equiv.addLeft (x+z)) (fun y => ψ (halfNorm B y)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change _ = ψ (-halfNorm B (x+z)) * ψ (halfNorm B ((x+z)+y))
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    halfNorm_add hs h2 (x+z), tuplePair_add_left, tuplePair_symm hs z y]
  congr 1
  ring

/-- Completing the square computes the square of the positive transform
composed with the quadratic phase. -/
theorem fourier_chirp_square (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0)
    (ψ : AddChar K ℂ) (f : (Fin n → V) → ℂ) (x : Fin n → V) :
    fourierPlus B ψ (chirp B ψ (fourierPlus B ψ (chirp B ψ f))) x =
      weilGamma B ψ ^ n * (ψ (-halfNorm B x) * fourier B ψ f x) := by
  have he (z : Fin n → V) :
      ψ (halfNorm B z) * ψ (-halfNorm B (x+z)) =
        ψ (-halfNorm B x) * ψ (-tuplePair B x z) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, halfNorm_add hs h2]
    congr 1
    ring
  unfold fourierPlus chirp
  simp_rw [mul_comm (ψ (halfNorm B _)) (c₁^n * _), mul_assoc (c₁^n * _)]
  rw [double_sum _ (fun y => ψ (halfNorm B y) * ψ (tuplePair B x y))
    (fun y z => ψ (tuplePair B y z)) (fun z => ψ (halfNorm B z) * f z)]
  simp_rw [gauss_shift hs h2]
  change _ = _ * (_ * (c₁ ^ n * ∑ z, f z * ψ (-tuplePair B x z)))
  rw [← gauss_columns]
  generalize (∑ y : Fin n → V, ψ (halfNorm B y)) = G
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  linear_combination (c₁ ^ n)^2 * f z * G * he z

/-- The cubic scalar relation (F₊D)³ = γⁿ on the full tuple space. -/
theorem fourier_chirp_cube (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0)
    (hp : Function.Surjective B.flip) (hψ : ψ ≠ 0)
    (f : (Fin n → V) → ℂ) :
    fourierPlus B ψ (chirp B ψ (fourierPlus B ψ (chirp B ψ
      (fourierPlus B ψ (chirp B ψ f))))) = (weilGamma B ψ ^ n) • f := by
  funext x
  rw [fourier_chirp_square hs h2, (fourier_inversion hs hp hψ _).1, chirp,
    ← mul_assoc (ψ _), ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, one_mul]
  rfl

end RamifiedSiegelSeries.FiniteFourier

module

public import RamifiedSiegelSeries.FourierInversion

/-!
# The signs of the three conjugation formulas in Section 13.1

We verify the intertwining identities for translations and modulations
directly on tuple functions. The determinant twist in the Levi operator
may be any scalar function, including the quadratic character.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset Matrix Local
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {n : ℕ}

/-- Right multiplication of the row of vectors by a scalar matrix. -/
def rightMul (x : Fin n → V) (A : Matrix (Fin n) (Fin n) K) (j : Fin n) : V :=
  ∑ i, A i j • x i

theorem rightMul_one (x : Fin n → V) : rightMul x (1 : Matrix (Fin n) (Fin n) K) = x := by
  funext i
  simp [rightMul, Matrix.one_apply, ite_smul]

theorem rightMul_add (x y : Fin n → V) (A : Matrix (Fin n) (Fin n) K) :
    rightMul (x+y) A = rightMul x A + rightMul y A := by
  funext i
  simp [rightMul,smul_add,sum_add_distrib]

theorem rightMul_mul (x : Fin n → V) (A C : Matrix (Fin n) (Fin n) K) :
    rightMul (rightMul x A) C = rightMul x (A*C) := by
  funext j
  simp only [rightMul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [mul_comm]

theorem tuplePair_rightMul (B : V →ₗ[K] V →ₗ[K] K) (x y : Fin n → V)
    (A : Matrix (Fin n) (Fin n) K) :
    tuplePair B (rightMul x A) y = tuplePair B x (rightMul y Aᵀ) := by
  simp only [tuplePair, rightMul, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, transpose_apply]
  rw [sum_comm]

private theorem halfGram_pair (B : V →ₗ[K] V →ₗ[K] K) (x : Fin n → V)
    (A : Matrix (Fin n) (Fin n) K) :
    pair (halfGram B x) A = tuplePair B (rightMul x A) x / 2 := by
  simp only [pair, halfGram, of_apply, tuplePair, rightMul, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem chirp_eq_unipotent (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ)
    (f : (Fin n → V) → ℂ) :
    chirp B ψ f = unipotent B ψ ⟨1, Matrix.isSymm_one⟩ f := by
  funext x
  simp [chirp, unipotent, halfNorm, halfGram_pair, rightMul_one]

private theorem halfGram_pair_add (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0)
    (x y : Fin n → V) (S : Sym n K) :
    pair (halfGram B (x+y)) S.val = pair (halfGram B x) S.val +
      tuplePair B y (rightMul y S.val) / 2 + tuplePair B x (rightMul y S.val) := by
  have hc (v w : Fin n → V) :
      tuplePair B (rightMul v S.val) w = tuplePair B v (rightMul w S.val) := by
    rw [tuplePair_rightMul,S.property]
  simp only [halfGram_pair, rightMul_add, tuplePair_add_left, tuplePair_add_right,
    tuplePair_symm hs (rightMul y S.val) x, hc]
  field_simp
  ring

/-- The upper unipotent takes (r,s) to (r,s-rb). -/
theorem unipotent_covariance (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0)
    (ψ : AddChar K ℂ) (S : Sym n K) (g : Heis B n) (f : (Fin n → V) → ℂ) :
    unipotent B ψ S (schrodinger ψ g f) =
      schrodinger ψ (⟨g.r, g.s-rightMul g.r S.val, g.z⟩ : Heis B n) (unipotent B ψ S f) := by
  funext x
  simp only [schrodinger_apply, unipotent, halfGram_pair_add hs h2, sub_eq_add_neg,
    tuplePair_add_right, tuplePair_neg_right, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- The Levi operator of (13.1), with determinant twist η. -/
def leviAction (η : K → ℂ) (a : GeneralLinearGroup (Fin n) K)
    (f : (Fin n → V) → ℂ) (x : Fin n → V) : ℂ :=
  η a.val.det ^ finrank K V * f (rightMul x a.val)

/-- The Levi element takes (r,s) to (r a⁻¹,s aᵀ). -/
theorem levi_covariance (ψ : AddChar K ℂ) (η : K → ℂ) (a : GeneralLinearGroup (Fin n) K)
    (g : Heis B n) (f : (Fin n → V) → ℂ) :
    leviAction η a (schrodinger ψ g f) =
      schrodinger ψ (⟨rightMul g.r (a⁻¹).val, rightMul g.s a.valᵀ, g.z⟩ : Heis B n)
        (leviAction η a f) := by
  funext x
  have hi : (a⁻¹).val * a.val = 1 := Units.inv_mul a
  simp only [schrodinger_apply, leviAction, ← tuplePair_rightMul, rightMul_add, rightMul_mul,
    hi, rightMul_one]
  rw [mul_left_comm]

variable [Fintype K] [Fintype V]

/-- The negative Fourier transform takes (r,s) to (−s,r). -/
theorem fourier_covariance (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0)
    (ψ : AddChar K ℂ) (g : Heis B n) (f : (Fin n → V) → ℂ) :
    fourier B ψ (schrodinger ψ g f) =
      schrodinger ψ (⟨-g.s,g.r,g.z⟩ : Heis B n) (fourier B ψ f) := by
  funext x
  rw [schrodinger_apply, fourier, fourier, mul_left_comm (ψ _), mul_sum (a := ψ _)]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight g.r) _ _ (fun y => ?_)
  change schrodinger ψ g f y * ψ (-tuplePair B x y) =
    ψ (g.z + tuplePair B x g.r + tuplePair B (-g.s) g.r / 2) *
      (f (y+g.r) * ψ (-tuplePair B (x + -g.s) (y+g.r)))
  rw [schrodinger_apply, mul_right_comm, mul_comm (f _), ← mul_assoc, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  simp only [tuplePair_add_left, tuplePair_add_right, tuplePair_neg_left,
    tuplePair_symm hs g.s g.r, tuplePair_symm hs g.s y]
  congr 2
  field_simp
  ring

end RamifiedSiegelSeries.FiniteFourier

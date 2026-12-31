module

public import RamifiedSiegelSeries.AtInfinityCounting
public import RamifiedSiegelSeries.Hyperbolic

/-!
# The unipotent average and compressed Fourier operator

The average over symmetric matrices projects onto functions supported on
the null cone. We evaluate the resulting double compression on every
rank indicator as an equality of functions on the entire tuple space.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset Local Matrix
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m n : ℕ}

def halfGram (B : V →ₗ[K] V →ₗ[K] K) (u : Fin n → V) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => B (u i) (u j) / 2

theorem halfGram_zero {B : V →ₗ[K] V →ₗ[K] K} (hs : ∀ x y, B x y = B y x)
    (h2 : (2:K) ≠ 0) (u : Fin n → V) :
    quad (halfGram B u) = quad 0 ↔ Isotropic B (columns K u) := by
  rw [isotropic_columns_iff]
  constructor
  · intro h i j
    let G := halfGram B u
    have hd (i : Fin n) : G i i = 0 := by
      simpa [quad, single_dotProduct, mulVec_single_one, G] using congrFun h (Pi.single i 1)
    have hp : G i j + G j i = 0 := by
      change quad G = quad 0 at h
      have he := congrFun h (Pi.single i 1 + Pi.single j 1)
      rw [add_comm]
      simpa only [quad, Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
        one_mul, mulVec_single_one, Matrix.col_apply, hd, Matrix.zero_apply, add_zero,
        zero_add] using he
    simp only [G, halfGram, of_apply, hs (u j) (u i), ← two_mul] at hp
    rwa [mul_div_cancel₀ _ h2] at hp
  · intro h
    have he : halfGram B u = 0 := by ext i j; simp [halfGram, h]
    rw [he]

private theorem field_primitive {ψ : AddChar K ℂ} (hψ : ψ ≠ 0) : Primitive ψ := by
  intro s hs
  by_contra! ha
  apply hψ
  apply AddChar.ext
  intro t
  simpa [div_mul_cancel₀ _ hs] using (ha (t/s))

/-- The unipotent phase from (13.1). -/
def unipotent (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ)
    (S : Sym n K) (f : (Fin n → V) → ℂ) (u : Fin n → V) : ℂ :=
  ψ (pair (halfGram B u) S.val) * f u

variable [Fintype K]

def projector (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ)
    (f : (Fin n → V) → ℂ) (u : Fin n → V) : ℂ :=
  ((Fintype.card K : ℂ) ^ (n*(n+1)/2))⁻¹ * ∑ S : Sym n K, unipotent B ψ S f u

variable {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ}

/-- Section 13.2. The unipotent average is the characteristic function
of the zero-Gram set acting by multiplication. -/
theorem projector_apply (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)
    (f : (Fin n → V) → ℂ) (u : Fin n → V) :
    projector B ψ f u = if Isotropic B (columns K u) then f u else 0 := by
  have hh := symmetric_orthogonality (field_primitive hψ) (halfGram B u) 0
  have hz (S : Sym n K) : pair (0 : Matrix (Fin n) (Fin n) K) S.val = 0 := by simp [pair]
  simp only [hz, neg_zero, add_zero, card_sym, Nat.cast_pow, halfGram_zero hs h2] at hh
  unfold projector unipotent
  rw [← sum_mul, hh]
  have hn : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs
  · rw [inv_mul_cancel_left₀ (pow_ne_zero _ hn)]
  simp

theorem projector_idempotent (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)
    (f : (Fin n → V) → ℂ) :
    projector B ψ (projector B ψ f) = projector B ψ f := by
  funext u
  simp only [projector_apply hs h2 hψ]
  split_ifs <;> rfl

theorem unipotent_fixed_iff (hs : ∀ x y, B x y = B y x) (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)
    (f : (Fin n → V) → ℂ) :
    (∀ S : Sym n K, unipotent B ψ S f = f) ↔
      ∀ u, ¬ Isotropic B (columns K u) → f u = 0 := by
  constructor
  · intro hf u hu
    have hp := projector_apply hs h2 hψ f u
    rw [ite_eq_right hu, projector] at hp
    simp_rw [hf] at hp
    have hn : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rwa [sum_const, card_univ, nsmul_eq_mul, card_sym, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ hn)] at hp
  · intro hf S
    funext u
    by_cases hu : Isotropic B (columns K u)
    · have hG : halfGram B u = 0 := by
        ext i j
        simp [halfGram,(isotropic_columns_iff u).mp hu]
      simp [unipotent, hG, pair, AddChar.map_zero_eq_one]
    simp [unipotent, hf u hu]

variable [Fintype V]

/-- Negative finite Fourier transform with normalization q^(-dim V · n / 2). -/
def fourier (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ) (f : (Fin n → V) → ℂ)
    (u : Fin n → V) : ℂ :=
  ((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ finrank K V) ^ n *
    ∑ v : Fin n → V, f v * ψ (-∑ i, B (u i) (v i))

def compressed (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ) (f : (Fin n → V) → ℂ) :=
  projector B ψ (fourier B ψ (projector B ψ f))

theorem projector_rankLift (h : SplitOdd B m) (hψ : ψ ≠ 0) (f : CVec (min m n)) :
    projector B ψ (rankLift B m n f) = rankLift B m n f := by
  funext u
  rw [projector_apply h.symm h.odd hψ]
  split_ifs with hu
  · rfl
  exact (sum_eq_zero fun _ _ => ite_eq_right fun hj => hu (mem_stratum.mp hj).2).symm

theorem rankLift_injective (h : SplitOdd B m) (n : ℕ) :
    Function.Injective (rankLift B m n) := by
  intro f g he
  funext i
  have hp := rankWeight_pos h n i
  unfold rankWeight at hp
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (stratum B n i.val).card by exact_mod_cast hp)
  exact (rankLift_eq f hu).symm.trans ((congrFun he u).trans (rankLift_eq g hu))

theorem compressed_rankLift (h : SplitOdd B m) (hψ : ψ ≠ 0) (n : ℕ)
    (f : CVec (min m n)) :
    compressed B ψ (rankLift B m n f) = restrictedFourier B ψ m n (rankLift B m n f) := by
  funext u
  rw [compressed, projector_rankLift h hψ, projector_apply h.symm h.odd hψ,
    fourier, h.dim, isotropic_columns_iff, restrictedFourier]
  split_ifs <;> rfl

/-- Equation (13.2) as an equality of functions on the whole tuple space. -/
theorem compression_intertwines (h : SplitOdd B m) (hψ : ψ ≠ 0) (n : ℕ)
    (f : CVec (min m n)) :
    compressed B ψ (rankLift B m n f) =
      rankLift B m n (C (Fintype.card K) m n *ᵥ f) :=
  (compressed_rankLift h hψ n f).trans (restrictedFourier_rankLift h hψ n f)

/-- The rank-space action of the double compression, its characteristic
polynomial, and the attained norm in counting measure. -/
theorem compression_spectrum (h : SplitOdd B m) (hψ : ψ ≠ 0) (n : ℕ) :
    let q := (Fintype.card K : ℝ)
    (∀ f : CVec (min m n), compressed B ψ (rankLift B m n f) =
      rankLift B m n (C q m n *ᵥ f)) ∧
    (C q m n).charpoly =
      (∏ j : Fin (min m n + 1), (Polynomial.X - Polynomial.C (AtInfinity.theta q n j))) ∧
    IsGreatest {r : ℝ | ∃ v : CVec (min m n),
      0 < ∑ Z, ‖rankLift B m n v Z‖^2 ∧
      r = Real.sqrt ((∑ Z, ‖compressed B ψ (rankLift B m n v) Z‖^2) /
        (∑ Z, ‖rankLift B m n v Z‖^2))}
      ((Real.sqrt q)⁻¹ ^ n) := by
  refine ⟨compression_intertwines h hψ n, C_spectrum h n, ?_⟩
  simp_rw [compressed_rankLift h hψ]
  exact rank_operator_norm h hψ n

end RamifiedSiegelSeries.FiniteFourier

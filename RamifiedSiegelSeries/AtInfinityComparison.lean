module

public import RamifiedSiegelSeries.AtInfinityCounting

/-! # Recovering the finite Fourier matrix from the local limit (14.4) -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix AtInfinity

namespace AtInfinity

/-- Solve (14.4) for H. -/
theorem H_from_M {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0) (n : ℕ) :
    let ζ := (Real.sqrt q : ℂ) * β
    H q n = ζ⁻¹ ^ n • (delta ζ n * (M q β n)ᵀ * delta ζ⁻¹ n) := by
  let ζ := (Real.sqrt q : ℂ) * β
  have hz := mul_ne_zero (sqrt_ne hq) hβ
  dsimp only
  rw [M_from_H hq hβ]
  ext i j
  simp only [delta,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.transpose_apply,inv_pow]
  field_simp

/-- The stable row basis is square once min(m,n) is identified with n. -/
def stableIndex {m n : ℕ} (hm : n ≤ m) : Fin (n+1) ≃ Fin (min m n+1) :=
  finCongr (by omega)

def stableW (q : ℝ) {m n : ℕ} (hm : n ≤ m) : Square n :=
  (W q m n).submatrix (stableIndex hm) id

theorem stableW_isUnit {q : ℝ} (hq : 1 < q) {m n : ℕ} (hm : n ≤ m) :
    IsUnit (stableW q hm) := by
  have he : stableW q hm =
      ((W q m n).submatrix id (first m n)).submatrix (stableIndex hm) (stableIndex hm) := by
    ext i j
    have h : first m n (stableIndex hm j) = j := Fin.ext rfl
    simp only [stableW,submatrix_apply,id_eq,h]
  rw [he, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (W_left_unit hq m n)

end AtInfinity

namespace FiniteFourier

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype K] {B : V →ₗ[K] V →ₗ[K] K} {m n : ℕ} {β : ℂ}

/-- In all dimensions the row-space map intertwines the actual Fourier
compression with the transposed local limit in its diagonal gauge. -/
theorem C_mul_W_from_M (h : SplitOdd B m) (hβ : β ≠ 0) (n : ℕ) :
    let q := (Fintype.card K : ℝ)
    let ζ := (Real.sqrt q : ℂ) * β
    C q m n * W q m n =
      ζ⁻¹ ^ n • (W q m n * delta ζ n * (AtInfinity.M q β n)ᵀ * delta ζ⁻¹ n) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  dsimp only
  rw [C_mul_W h,H_from_M hq hβ,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc]

/-- The square change of basis of Theorem 14.2. The reindexing just
identifies min(m,n) with n. -/
theorem C_from_M (h : SplitOdd B m) (hβ : β ≠ 0) (hm : n ≤ m) :
    let q := (Fintype.card K : ℝ)
    let ζ := (Real.sqrt q : ℂ) * β
    (C q m n).submatrix (stableIndex hm) (stableIndex hm) =
      ζ⁻¹ ^ n • (stableW q hm * delta ζ n * (AtInfinity.M q β n)ᵀ *
        delta ζ⁻¹ n * (stableW q hm)⁻¹) := by
  let q : ℝ := Fintype.card K
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := K))
  let e := stableIndex hm
  have hc : (C q m n).submatrix e e * stableW q hm = stableW q hm * H q n := by
    rw [stableW,Matrix.submatrix_mul_equiv _ _ _ e, C_mul_W h,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (stableW_isUnit hq hm)
  have he := congrArg (· * (stableW q hm)⁻¹) hc
  dsimp only at he ⊢
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hd,H_from_M hq hβ, Matrix.mul_smul,
    Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc] at he
  exact he

end FiniteFourier
end RamifiedSiegelSeries

module

public import RamifiedSiegelSeries.AtInfinityQuotient

/-!
# The surviving Krawtchouk modes

The row change W factors through precisely the first min(m,n)+1
left eigenvectors of H. The proof uses a polynomial dimension count,
so it also applies when the eigenvalues are repeated.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.AtInfinity
open Matrix Finset Polynomial

variable {m n i : ℕ} {q : ℝ}

private def evaluation (q : ℝ) (m n : ℕ) : CVec m →ₗ[ℂ] CVec n where
  toFun c r := (Real.sqrt q : ℂ)⁻¹ ^ r.val *
    ∑ k : Fin (m+1), c k * ((q:ℂ)^r.val)⁻¹ ^ k.val
  map_add' c d := by
    funext r
    simp only [Pi.add_apply,add_mul,sum_add_distrib,mul_add]
  map_smul' a c := by
    funext r
    simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    rw [mul_left_comm]

private theorem eval_mem (q : ℝ) {p : ℂ[X]} {v : CVec n} (hd : p.natDegree ≤ m)
    (he : ∀ r, v r = (Real.sqrt q : ℂ)⁻¹ ^ r.val * p.eval ((q:ℂ)^r.val)⁻¹) :
    v ∈ LinearMap.range (evaluation q m n) := by
  have hp : p ∈ degreeLT ℂ (m+1) := by
    rw [degreeLT_succ_eq_degreeLE,mem_degreeLE]
    exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hd)
  refine ⟨degreeLTEquiv ℂ (m+1) ⟨p,hp⟩,?_⟩
  funext r
  rw [he r,eval_eq_sum_degreeLTEquiv hp]
  rfl

private theorem prod_degree (i : ℕ) (f : ℕ → ℂ[X]) (hf : ∀ k, (f k).natDegree ≤ 1) :
    (∏ k ∈ range i, f k).natDegree ≤ i := by
  exact (natDegree_prod_le _ _).trans ((sum_le_sum (fun k _ => hf k)).trans (by simp))

private theorem W_mem (hq : 1 < q) (m n : ℕ) (i : Fin (min m n + 1)) :
    (W q m n).row i ∈ LinearMap.range (evaluation q m n) := by
  let p (k : ℕ) := 1-C ((q:ℂ)^k)*X
  have hp (k) : (p k).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  apply eval_mem q (p := C (numer q n i.val)⁻¹ * (X^(m-i.val)*∏ k ∈ range i.val, p k))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
      ((Nat.add_le_add (natDegree_X_pow_le _) (prod_degree _ _ hp)).trans (by omega)))
  intro r
  have h0 := Full.nz hq
  have hf (k : ℕ) : (p k).eval ((q:ℂ)^r.val)⁻¹ =
      ((q:ℂ)^r.val)⁻¹ * ((q:ℂ)^r.val-(q:ℂ)^k) := by
    rw [show p k = _ from rfl, eval_sub, eval_one, eval_mul,eval_X,eval_C,mul_sub,
      inv_mul_cancel₀ (pow_ne_zero _ h0),mul_comm _ ((q:ℂ)^k)]
  rw [Matrix.row_apply,W_entry hq,eval_mul,eval_C,eval_mul,eval_pow,eval_X,eval_prod]
  simp_rw [hf]
  rw [prod_mul_distrib,prod_const,card_range,
    ← mul_assoc (((q:ℂ)^r.val)⁻¹ ^ (m-i.val)), ← pow_add,Nat.sub_add_cancel (by omega)]
  simp only [numer,mul_pow,inv_pow,← pow_mul,mul_comm m r.val,div_eq_mul_inv]
  ring

/-- The rectangular matrix formed by keeping the first rows of the full left eigenbasis. -/
def retained (q : ℝ) (m n : ℕ) : Matrix (Fin (min m n + 1)) (Fin (n+1)) ℂ :=
  (fullK q (Real.sqrt q : ℂ)⁻¹ n)ᵀ.submatrix (first m n) id

private theorem retained_mem (hq : 1 < q) (m n : ℕ) (j : Fin (min m n+1)) :
    (retained q m n).row j ∈ LinearMap.range (evaluation q m n) := by
  let p (k : ℕ) := C ((q:ℂ)^k)-C ((q:ℂ)^n)*X
  have hp (k) : (p k).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  apply eval_mem q (p := ∑ l ∈ range (j.val+1),
    C (kCoef q n j.val l : ℂ) * ∏ k ∈ range l, p k)
  · exact natDegree_sum_le_of_forall_le _ _ fun l hl => (natDegree_C_mul_le _ _).trans
      ((prod_degree _ _ hp).trans (by have := mem_range.mp hl; omega))
  intro r
  have h0 := Full.nz hq
  have hf (k : ℕ) : (p k).eval ((q:ℂ)^r.val)⁻¹ = (q:ℂ)^k-(q:ℂ)^(n-r.val) := by
    simp only [p,eval_sub,eval_C,eval_mul,eval_X,
      pow_sub₀ _ h0 (show r.val ≤ n by omega)]
  simp only [Matrix.row_apply,retained,Matrix.submatrix_apply,transpose_apply,fullK,
    Matrix.of_apply,cFullCol,id_eq,fullCol,cut,P,kSeries,kNewton, first,Fin.val_castLE,
    Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
    eval_finsetSum,eval_mul,eval_C,eval_prod,hf]

private theorem retained_span (hq : 1 < q) (m n : ℕ) :
    Submodule.span ℂ (Set.range (retained q m n).row) = LinearMap.range (evaluation q m n) := by
  have hi : LinearIndependent ℂ (retained q m n).row :=
    (cFullCol_independent hq (inv_ne_zero (sqrt_ne hq)) n).comp (first m n)
      (Fin.castLE_injective _)
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (retained_mem hq m n))
  rw [finrank_span_eq_card hi,Fintype.card_fin]
  have h₁ := LinearMap.finrank_range_le (evaluation q m n)
  have h₂ := Submodule.finrank_le (LinearMap.range (evaluation q m n))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h₁ h₂
  rcases le_total m n with h|h
  · rw [min_eq_left h]; exact h₁
  · rw [min_eq_right h]; exact h₂

/-- Row factorization by an invertible square change of coordinates. -/
theorem W_retained (hq : 1 < q) (m n : ℕ) :
    ∃ A : Square (min m n), IsUnit A ∧ W q m n = A * retained q m n := by
  have he (i : Fin (min m n + 1)) :
      ∃ c : CVec (min m n), ∑ j, c j • (retained q m n).row j = (W q m n).row i := by
    rw [← Submodule.mem_span_range_iff_exists_fun,retained_span hq]
    exact W_mem hq m n i
  choose c hc using he
  let A : Square (min m n) := Matrix.of c
  have h : W q m n = A * retained q m n := by
    ext i r
    rw [Matrix.mul_apply]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply] using!
      (congrFun (hc i) r).symm
  refine ⟨A,?_,h⟩
  have hu := W_left_unit hq m n
  rw [h,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_dvd_unit (dvd_mul_right _ _) hu)

theorem retained_mul_H (hq : 1 < q) (m n : ℕ) :
    retained q m n * H q n =
      Matrix.diagonal (fun j : Fin (min m n + 1) => theta q n j) * retained q m n := by
  have h := congrArg Matrix.transpose (M_mul_K hq (Real.sqrt q : ℂ)⁻¹ n)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose] at h
  ext i r
  have he := congrArg (fun A : Square n => A (first m n i) r) h
  rw [Matrix.diagonal_mul]
  simpa only [Matrix.diagonal_mul] using! he

/-- Coordinates in the quotient by ker W. The left square block is invertible. -/
def compression (q : ℝ) (m n : ℕ) : Square (min m n) :=
  ((W q m n * H q n).submatrix id (first m n)) *
    ((W q m n).submatrix id (first m n))⁻¹

theorem compression_unique (hq : 1 < q) {B : Square (min m n)} (hb : B * W q m n = W q m n * H q n) :
    B = compression q m n := by
  rw [compression, ← hb, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id,Matrix.mul_nonsing_inv_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (W_left_unit hq m n))]

/-- Simultaneous quotient construction and diagonalization.
In particular, every finite matrix satisfying the row-space identity
has precisely this diagonal form. -/
theorem compression_spectrum (hq : 1 < q) (m n : ℕ) :
    compression q m n * W q m n = W q m n * H q n ∧
    ∃ A : Square (min m n), IsUnit A ∧
      A⁻¹ * compression q m n * A =
        Matrix.diagonal (fun j : Fin (min m n + 1) => theta q n j) := by
  obtain ⟨A,hA,hW⟩ := W_retained hq m n
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hA
  let D := Matrix.diagonal fun j : Fin (min m n + 1) => theta q n j
  have h : A * D * A⁻¹ * W q m n = W q m n * H q n := by
    rw [hW,← Matrix.mul_assoc,Matrix.mul_assoc (A*D),Matrix.nonsing_inv_mul _ hd,
      Matrix.mul_one,Matrix.mul_assoc,Matrix.mul_assoc,retained_mul_H hq]
  rw [← compression_unique hq h]
  refine ⟨h,A,hA,?_⟩
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd,Matrix.mul_one]

theorem charpoly_of_row_identity (hq : 1 < q) {B : Square (min m n)}
    (hb : B * W q m n = W q m n * H q n) :
    B.charpoly =
      ∏ j : Fin (min m n + 1), (Polynomial.X - Polynomial.C (theta q n j)) := by
  obtain ⟨A,hA,he⟩ := (compression_spectrum hq m n).2
  rw [compression_unique hq hb,← Matrix.charpoly_diagonal,← he,Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
    Matrix.one_mul]

end RamifiedSiegelSeries.AtInfinity

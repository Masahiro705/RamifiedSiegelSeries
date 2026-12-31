module

public import RamifiedSiegelSeries.AtInfinitySpectrum
public import RamifiedSiegelSeries.FiniteFourierRecursion

/-!
# Sharp counting-measure norm of the rank transform (§14.3)

Work with the square of the weighted norm. Orthogonality is needed only
between *distinct* eigenvalues. A nonnegative remainder in the norm
identity gives the upper bound, and column zero attains it.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.AtInfinity
open Matrix Finset
open scoped ComplexConjugate

variable {n m : ℕ} {q : ℝ}

/-- Weighted counting norm squared. -/
def normSq (w : Fin (n+1) → ℝ) (v : CVec n) : ℝ :=
  ∑ i, w i * ‖v i‖^2

private def form (w : Fin (n+1) → ℝ) (v u : CVec n) : ℂ :=
  ∑ i, (w i : ℂ) * (v i * conj (u i))

private theorem form_self (w : Fin (n+1) → ℝ) (v : CVec n) :
    form w v v = (normSq w v : ℂ) := by
  simp only [form,normSq,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_sum,Complex.ofReal_mul]

private theorem symmetric_form {A : Square n} {w : Fin (n+1) → ℝ}
    (h : ∀ i j, (w i:ℂ) * A i j = (w j:ℂ) * conj (A j i)) (u v : CVec n) :
    form w (A *ᵥ u) v = form w u (A *ᵥ v) := by
  simp only [form, mulVec,dotProduct,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  linear_combination (u j * conj (v i)) * h i j

private theorem form_scale (w : Fin (n+1) → ℝ) (v u : CVec n) (a b : ℂ) :
    form w (a • v) (b • u) = (a * conj b) * form w v u := by
  simp only [form,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem form_cols (w : Fin (n+1) → ℝ) (A : Square n) (x : CVec n) :
    form w (A *ᵥ x) (A *ᵥ x) =
      ∑ j, ∑ k, (x j * conj (x k)) * form w (A.col j) (A.col k) := by
  simp only [form,mulVec,dotProduct,map_sum,map_mul,Matrix.col_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  ring

private theorem form_orthogonal {B A : Square n} {w : Fin (n+1) → ℝ}
    (h : ∀ i j, (w i:ℂ) * B i j = (w j:ℂ) * conj (B j i)) {d : CVec n}
    (he : ∀ j, B *ᵥ A.col j = d j • A.col j) (hr : ∀ i, conj (d i) = d i)
    {j k : Fin (n+1)} (hd : d j ≠ d k) : form w (A.col j) (A.col k) = 0 := by
  have hh := symmetric_form h (A.col j) (A.col k)
  rw [he,he,show form w (d j • A.col j) (A.col k) =
    d j * form w (A.col j) (A.col k) by
      simpa using form_scale w (A.col j) (A.col k) (d j) 1,
    show form w (A.col j) (d k • A.col k) = d k * form w (A.col j) (A.col k) by
      simpa [hr] using form_scale w (A.col j) (A.col k) 1 (d k)] at hh
  exact (mul_eq_zero.mp (by rw [sub_mul,hh,sub_self] :
    (d j - d k) * form w (A.col j) (A.col k) = 0)).resolve_left (sub_ne_zero.mpr hd)

private theorem norm_bound {B A : Square n} {w : Fin (n+1) → ℝ}
    (hw : ∀ i, 0 < w i) (h : ∀ i j, (w i:ℂ) * B i j = (w j:ℂ) * conj (B j i))
    {d : CVec n} (he : ∀ j, B *ᵥ A.col j = d j • A.col j)
    (hr : ∀ i, conj (d i) = d i) (hm : ∀ j, ‖d j‖ ≤ ‖d 0‖) (x : CVec n) :
    normSq w (B *ᵥ A *ᵥ x) ≤ ‖d 0‖^2 * normSq w (A *ᵥ x) := by
  let b (j : Fin (n+1)) := Real.sqrt (‖d 0‖^2 - ‖d j‖^2)
  let L : Square n := A * Matrix.diagonal (fun j => (b j : ℂ))
  have hA (j : Fin (n+1)) : (B*A).col j = d j • A.col j := by
    rw [← he]; rfl
  have hL (j : Fin (n+1)) : L.col j = (b j : ℂ) • A.col j := by
    funext i
    simp [L,mul_comm]
  have hid : normSq w (B *ᵥ A *ᵥ x) + normSq w (L *ᵥ x) = ‖d 0‖^2 * normSq w (A *ᵥ x) := by
    apply Complex.ofReal_injective
    rw [mulVec_mulVec,Complex.ofReal_add,Complex.ofReal_mul,← form_self,← form_self,← form_self,
      form_cols,form_cols,form_cols,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hA,hA,hL,hL,form_scale,form_scale]
    by_cases hd : d j = d k
    · have hb : b j = b k := by simp [b,hd]
      have hs : (b k)^2 = ‖d 0‖^2 - ‖d k‖^2 :=
        Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hm k) 2))
      rw [hd, hb, Complex.mul_conj, Complex.normSq_eq_norm_sq,Complex.conj_ofReal,
        ← sq,← Complex.ofReal_pow,hs,Complex.ofReal_sub]
      ring
    · rw [form_orthogonal h he hr hd]
      ring
  rw [← hid]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))

theorem theta_norm_le (hq : 1 < q) (n j : ℕ) :
    ‖theta q n j‖ ≤ ‖theta q n 0‖ := by
  simp only [theta,mode,norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,
    Nat.zero_mul,pow_zero,div_one,mul_one]
  apply mul_le_of_le_one_right (by positivity)
  rw [Complex.norm_of_nonneg (zero_lt_one.trans hq).le]
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hq.le) |>.trans (by simp)

theorem theta_norm_zero (q : ℝ) (n : ℕ) :
    ‖theta q n 0‖ = (Real.sqrt q)⁻¹ ^ n := by
  simp [theta,mode,norm_pow,abs_of_nonneg (Real.sqrt_nonneg q)]

/-- The squared bound and a nonzero attaining vector, in counting coordinates. -/
theorem sharp_counting_bound (hq : 1 < q) {B : Square (min m n)}
    (hb : B * W q m n = W q m n * H q n)
    (w : Fin (min m n+1) → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∀ i j, (w i:ℂ) * B i j = (w j:ℂ) * conj (B j i)) :
    (∀ v : CVec (min m n), normSq w (B *ᵥ v) ≤ ((Real.sqrt q)⁻¹ ^ n)^2 * normSq w v) ∧
    ∃ v : CVec (min m n), 0 < normSq w v ∧
      normSq w (B *ᵥ v) = ((Real.sqrt q)⁻¹ ^ n)^2 * normSq w v := by
  obtain ⟨A,hA,he⟩ := (compression_spectrum hq m n).2
  rw [← compression_unique hq hb] at he
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hA
  let d : CVec (min m n) := fun j => theta q n j
  have he' (j : Fin (min m n+1)) : B *ᵥ A.col j = d j • A.col j := by
    have h := congrArg (A * ·) he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,Matrix.one_mul] at h
    funext i
    change (B*A) i j = d j * A i j
    rw [h,Matrix.mul_diagonal,mul_comm]
  have hr (j : Fin (min m n+1)) : conj (d j) = d j := by simp [d,theta,mode]
  rw [← theta_norm_zero q]
  constructor
  · intro v
    have h := norm_bound hw hs he' hr (fun j => theta_norm_le hq n j) (A⁻¹ *ᵥ v)
    rw [mulVec_mulVec _ A, Matrix.mul_nonsing_inv _ hd,one_mulVec] at h
    exact h
  · refine ⟨A.col 0,?_,?_⟩
    · have hv := (Matrix.linearIndependent_cols_of_isUnit hA).ne_zero 0
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      exact sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
        ⟨i,mem_univ _,mul_pos (hw i) (pow_pos (norm_pos_iff.mpr hi) _)⟩
    · rw [he',normSq,normSq,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [d,Fin.val_zero,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
      ring

end RamifiedSiegelSeries.AtInfinity

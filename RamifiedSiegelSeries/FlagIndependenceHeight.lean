module

public import RamifiedSiegelSeries.GlobalFlagPrime
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Height growth along the real Siegel torus

Scaling the lower block by the inverse of t+1, and multiplying the
squared volume by (t+1)^(2n), leaves the standard parabolic term
unchanged. Every other term grows by at least one squared minor.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.CuspLimit
open Matrix Finset Filter Topology
variable {n : ℕ}

def r (t : ℕ) : ℝ := t+1

theorem r_pos (t : ℕ) : 0 < r t := by unfold r; positivity

def factor (t : ℕ) : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => r t) (fun _ => (r t)⁻¹)

def torus (n t : ℕ) : Sp n ℝ :=
  ⟨diagonal (factor t),by
    let a := diagonal (fun _ : Fin n => r t)
    let d := diagonal (fun _ : Fin n => (r t)⁻¹)
    have he : diagonal (factor t) = fromBlocks a 0 0 d := by
      ext (i|i) (j|j) <;> simp [a,d,factor,diagonal_apply]
    have h : aᵀ*d = 1 := by
      simp [a,d,diagonal_mul_diagonal,mul_inv_cancel₀ (r_pos t).ne']
    rw [he,SymplecticGroup.fromBlocks_mem_iff]
    simp [h]⟩

def weight (t : ℕ) (i : Fin n ⊕ Fin n) := r t * factor t i

theorem weight_ge (t : ℕ) (i : Fin n ⊕ Fin n) : 1 ≤ weight t i := by
  rcases i with i|i
  · change 1 ≤ r t * r t
    have h : 1 ≤ r t := by simp [r]
    exact one_le_mul_of_one_le_of_one_le h h
  · exact (mul_inv_cancel₀ (r_pos t).ne').symm.le

def scale (n t : ℕ) := (r t ^ n)^2

theorem scale_pos (n t : ℕ) : 0 < scale n t := sq_pos_of_pos (pow_pos (r_pos t) _)

theorem tensor_diag (f : Fin n ⊕ Fin n → ℝ) :
    tensor (diagonal f) = diagonal (fun j : Choice n => ∏ k, f (j k)) := by
  ext i j
  rw [tensor,of_apply,diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  rw [ite_eq_right h]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ k) (diagonal_apply_ne _ hk)

theorem height_scale (t : ℕ) (δ : Sp n ℤ) :
    (n.factorial:ℝ) * (scale n t * volSq δ (torus n t)) =
      ∑ j : Choice n, ((plucker δ j:ℝ) * ∏ k, weight t (j k))^2 := by
  rw [mul_left_comm,show (n.factorial:ℝ) * volSq δ (torus n t) =
    height (metric (torus n t)) (plucker δ) from (metric_height δ _).symm]
  change scale n t * height (tensor (diagonal (factor t)) *
    (tensor (diagonal (factor t)))ᵀ) (plucker δ) = _
  rw [tensor_diag,diagonal_transpose,diagonal_mul_diagonal,height,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mulVec_diagonal,weight,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,scale]
  ring

theorem scale_zero (n : ℕ) : scale n 0 = 1 := by simp [scale,r]

theorem torus_zero (n : ℕ) : torus n 0 = 1 := by
  apply Subtype.ext
  change diagonal (factor 0) = (1 : Mat n ℝ)
  rw [← diagonal_one]
  exact congrArg diagonal (funext fun i => by cases i <;> simp [factor,r])

theorem scaled_ge (t : ℕ) (δ : Sp n ℤ) :
    volSq δ 1 ≤ scale n t * volSq δ (torus n t) := by
  have hf : (0:ℝ) < n.factorial := by positivity
  apply le_of_mul_le_mul_left _ hf
  have he := height_scale 0 δ
  rw [scale_zero,one_mul,torus_zero] at he
  rw [he,height_scale]
  refine sum_le_sum fun j _ => ?_
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h : ∀ i : Fin n ⊕ Fin n, weight 0 i = 1 := by
    intro i
    cases i <;> simp [weight,r,factor]
  simp only [h,prod_const_one,one_pow]
  exact one_le_pow₀ (one_le_prod₀ (fun k _ => weight_ge t (j k)))

theorem scaled_one (t : ℕ) :
    scale n t * volSq (1 : Sp n ℤ) (torus n t) = 1 := by
  have he : lower (1 : Sp n ℤ) (torus n t) =
      fromCols 0 (diagonal fun _ => (r t)⁻¹) := by
    unfold lower realSp
    change ((Int.castRingHom ℝ).mapMatrix 1 * diagonal (factor t)).submatrix _ _ = _
    rw [map_one,Matrix.one_mul]
    ext i (j|j) <;> simp [factor,diagonal_apply]
  rw [volSq,he,transpose_fromCols,fromCols_mul_fromRows]
  simp only [transpose_zero,Matrix.zero_mul,zero_add,diagonal_transpose,
    diagonal_mul_diagonal,det_diagonal,prod_const,card_univ,Fintype.card_fin,scale]
  rw [← sq,← pow_mul ((r t)⁻¹),mul_comm 2 n,pow_mul,inv_pow,inv_pow,mul_inv_cancel₀
    (pow_ne_zero _ (pow_ne_zero _ (r_pos t).ne'))]

theorem scaled_parabolic (t : ℕ) {δ : Sp n ℤ} (hd : δ.val.toBlocks₂₁ = 0) :
    scale n t * volSq δ (torus n t) = 1 := by
  have h := (plucker_eq_or_neg_iff δ 1).mpr (by simpa)
  have hf : (0:ℝ) < n.factorial := by positivity
  apply mul_left_cancel₀ hf.ne'
  rw [← scaled_one (n := n) t,height_scale,height_scale]
  rcases h with h|h <;> simp [h]

theorem exists_left {δ : Sp n ℤ} (hd : δ.val.toBlocks₂₁ ≠ 0) :
    ∃ (j : Choice n) (k i : Fin n), j k = Sum.inl i ∧ plucker δ j ≠ 0 := by
  by_contra! h
  have he : plucker δ = δ.val.toBlocks₂₂.det • plucker 1 := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hj : ∃ k i, j k = Sum.inl i
    · obtain ⟨k,i,hi⟩ := hj
      rw [h j k i hi,plucker,Matrix.det_eq_zero_of_column_eq_zero (A := (1 : Sp n ℤ).val.submatrix Sum.inr j) k,mul_zero]
      intro u
      change (1 : Mat n ℤ) (Sum.inr u) (j k) = 0
      simp [hi]
    have hx (k) : ∃ i, j k = Sum.inr i := by
      cases hk : j k with
      | inl i => exact False.elim (hj ⟨k,i,hk⟩)
      | inr i => exact ⟨i,rfl⟩
    choose v hv using hx
    have hv' : δ.val.submatrix Sum.inr j =
        δ.val.toBlocks₂₂ * (1 : Mat n ℤ).submatrix Sum.inr j := by
      ext i k
      simp [Matrix.mul_apply,hv,Matrix.one_apply,Matrix.toBlocks₂₂]
    rw [plucker,hv',Matrix.det_mul]
    rfl
  exact hd (plucker_stabilizer (by
    intro hz
    rw [hz,zero_smul] at he
    exact plucker_ne_zero δ he) he)

theorem scaled_tendsto {δ : Sp n ℤ} (hd : δ.val.toBlocks₂₁ ≠ 0) :
    Tendsto (fun t => scale n t * volSq δ (torus n t)) atTop atTop := by
  obtain ⟨j,k,i,hk,hj⟩ := exists_left hd
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun t => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun t => ∏ l, weight t (j l)) atTop atTop := by
    refine tendsto_atTop_mono ?_ (hr.atTop_mul_atTop₀ hr)
    intro t
    rw [← prod_erase_mul _ (fun l => weight t (j l)) (mem_univ k),hk]
    exact le_mul_of_one_le_left (mul_nonneg (r_pos t).le (r_pos t).le)
      (one_le_prod₀ (fun l _ => weight_ge _ _))
  have hf : (0:ℝ) < n.factorial := by positivity
  have hδ : (0:ℝ) < (plucker δ j:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hj)
  refine tendsto_atTop_mono ?_
    (((hp.atTop_pow₀ (show 2 ≠ 0 by decide)).const_mul_atTop hδ).atTop_div_const hf)
  intro t
  rw [div_le_iff₀ hf,mul_comm _ (n.factorial:ℝ),height_scale,← mul_pow]
  exact single_le_sum (f := fun u => ((plucker δ u:ℝ) * ∏ l, weight t (u l))^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

end RamifiedSiegelSeries.Spherical.CuspLimit

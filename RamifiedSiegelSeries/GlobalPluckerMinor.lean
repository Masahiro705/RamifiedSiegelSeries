module

public import RamifiedSiegelSeries.GlobalPlucker
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Ordered maximal minors and the integral Siegel parabolic

Expand each column by multilinearity. Repeated choices contribute zero
automatically. Equality up to an integral unit is invariant under right
translation, so the stabilizer is determined at the identity. Replacing
one column of the right block at a time then gives the assertion by
Cramer's rule.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix

theorem det_minor_mul {R : Type*} [CommRing R] {m n l : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n R) (g : Matrix n l R) (j : m → l) :
    ((A*g).submatrix id j).det =
      ∑ i : m → n, (A.submatrix id i).det * ∏ k, g (i k) (j k) := by
  let D := (Matrix.detRowAlternating : (m → R) [⋀^m]→ₗ[R] R).toMultilinearMap
  have he : ((A*g).submatrix id j)ᵀ =
      Matrix.of (fun k => ∑ i : n, g i (j k) • A.col i) := by
    ext k u
    simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
  rw [← det_transpose,he]
  change D (fun k => ∑ i : n, g i (j k) • A.col i) = _
  rw [D.map_sum (α := fun _ => n) (fun k i => g i (j k) • A.col i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,← det_transpose,← det_mul_column]
  rfl

theorem det_submatrix_mul {R : Type*} [CommRing R] {n : ℕ}
    (A g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (j : Choice n) :
    ((A*g).submatrix Sum.inr j).det =
      ∑ i : Choice n, (A.submatrix Sum.inr i).det * ∏ k, g (i k) (j k) := by
  have he : (A*g).submatrix Sum.inr j =
      ((A.submatrix Sum.inr id) * g).submatrix id j := by
    ext i k
    simp [Matrix.mul_apply]
  rw [he,det_minor_mul]
  rfl

variable {n : ℕ}

theorem plucker_mul (g h : symplecticGroup (Fin n) ℤ) (j : Choice n) :
    plucker (g*h) j = ∑ i : Choice n, plucker g i * ∏ k, h.val (i k) (j k) :=
  det_submatrix_mul g.val h.val j

theorem plucker_identity :
    plucker (1 : symplecticGroup (Fin n) ℤ) Sum.inr = 1 := by
  have he : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).submatrix Sum.inr Sum.inr = 1 := by
    ext i j
    simp [Matrix.one_apply]
  exact (congrArg Matrix.det he).trans det_one

theorem plucker_ne_zero (g : symplecticGroup (Fin n) ℤ) : plucker g ≠ 0 := by
  intro h
  have he := plucker_mul g g⁻¹ Sum.inr
  rw [mul_inv_cancel,plucker_identity,h] at he
  simp at he

theorem plucker_right {g h : symplecticGroup (Fin n) ℤ} {a : ℤ}
    (he : plucker g = a • plucker h) (k : symplecticGroup (Fin n) ℤ) :
    plucker (g*k) = a • plucker (h*k) := by
  funext j
  simp only [Pi.smul_apply,plucker_mul,he,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem plucker_replace (g : symplecticGroup (Fin n) ℤ) (i k : Fin n) :
    plucker g (Function.update Sum.inr i (Sum.inl k)) =
      cramer g.val.toBlocks₂₂ (g.val.toBlocks₂₁.col k) i := by
  rw [plucker,cramer_apply]
  congr 1
  ext a b
  by_cases hb : b = i
  · subst b
    simp [Matrix.toBlocks₂₁]
  · simp [hb,Matrix.toBlocks₂₂]

theorem plucker_stabilizer {g : symplecticGroup (Fin n) ℤ} {a : ℤ} (ha : a ≠ 0)
    (he : plucker g = a • plucker 1) : g.val.toBlocks₂₁ = 0 := by
  have hd : g.val.toBlocks₂₂.det = a := by
    change plucker g Sum.inr = a
    rw [he,Pi.smul_apply,smul_eq_mul,plucker_identity,mul_one]
  have hc : (1 : symplecticGroup (Fin n) ℤ).val.toBlocks₂₁ = 0 := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).toBlocks₂₁ = 0
    rw [← fromBlocks_one,toBlocks_fromBlocks₂₁]
  have h (k : Fin n) : cramer g.val.toBlocks₂₂ (g.val.toBlocks₂₁.col k) = 0 := by
    funext i
    rw [← plucker_replace,he,Pi.smul_apply,plucker_replace,hc]
    simp
  ext i j
  have hv := mulVec_cramer g.val.toBlocks₂₂ (g.val.toBlocks₂₁.col j)
  rw [h j,mulVec_zero,hd] at hv
  exact (mul_eq_zero.mp (show a * g.val.toBlocks₂₁ i j = 0 from (congrFun hv i).symm)).resolve_left ha

theorem parabolic_unit (g : symplecticGroup (Fin n) ℤ) (h : g.val.toBlocks₂₁ = 0) :
    IsUnit g.val.toBlocks₂₂.det := by
  have hg := g.property
  rw [← fromBlocks_toBlocks g.val,h] at hg
  have he := (SymplecticGroup.fromBlocks_mem_iff.mp hg).2.2
  rw [transpose_zero,Matrix.zero_mul,sub_zero] at he
  have hd := congrArg Matrix.det he
  rw [det_mul,det_transpose,det_one] at hd
  exact isUnit_of_dvd_one ⟨_,by rw [mul_comm,hd]⟩

theorem plucker_parabolic_mul (g h : symplecticGroup (Fin n) ℤ) (hc : g.val.toBlocks₂₁ = 0) :
    plucker (g*h) = g.val.toBlocks₂₂.det • plucker h := by
  funext j
  have he : (g.val*h.val).submatrix Sum.inr j =
      g.val.toBlocks₂₂ * h.val.submatrix Sum.inr j := by
    ext a b
    have hz (k : Fin n) : g.val (Sum.inr a) (Sum.inl k) = 0 :=
      congrArg (fun A => A a k) hc
    simp [Matrix.mul_apply,Fintype.sum_sum_type,hz,Matrix.toBlocks₂₂]
  change ((g.val*h.val).submatrix Sum.inr j).det = g.val.toBlocks₂₂.det * _
  rw [he,det_mul]
  rfl

/-- The unoriented Plücker tuple distinguishes integral Siegel parabolic cosets. -/
theorem plucker_eq_unit_iff (g h : symplecticGroup (Fin n) ℤ) :
    (∃ u : ℤˣ, plucker g = (u:ℤ) • plucker h) ↔ (g*h⁻¹).val.toBlocks₂₁ = 0 := by
  constructor
  · rintro ⟨u,hu⟩
    have he := plucker_right hu h⁻¹
    rw [mul_inv_cancel] at he
    exact plucker_stabilizer u.ne_zero he
  · intro hc
    obtain ⟨u,hu⟩ := parabolic_unit _ hc
    refine ⟨u,?_⟩
    have he := plucker_parabolic_mul (g*h⁻¹) h hc
    rwa [inv_mul_cancel_right,← hu] at he

theorem plucker_eq_or_neg_iff (g h : symplecticGroup (Fin n) ℤ) :
    (plucker g = plucker h ∨ plucker g = -plucker h) ↔ (g*h⁻¹).val.toBlocks₂₁ = 0 := by
  rw [← plucker_eq_unit_iff]
  constructor
  · rintro (he|he)
    · exact ⟨1,by simpa using he⟩
    · exact ⟨-1,by simpa using he⟩
  · rintro ⟨u,hu⟩
    rcases Int.isUnit_iff.mp u.isUnit with he|he
    · exact Or.inl (by simpa [he] using hu)
    · exact Or.inr (by simpa [he] using hu)

end RamifiedSiegelSeries.Spherical

module

public import RamifiedSiegelSeries.GlobalMetric
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Integral saturation of a Lagrangian frame

For a frame admitting a right inverse up to a nonzero scalar, choose
coordinates in its image over ℤ. This gives a split frame. A triangular
correction of its dual completes it to an integral symplectic matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Comparison
open Matrix

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Frame (n : ℕ) := Matrix (Fin n) (Fin n ⊕ Fin n) ℤ

variable {n : ℕ}

theorem split_frame (A : Frame n) (B : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ) {p : ℤ} (hp : p ≠ 0)
    (h : A * B = p • (1 : Sq n)) :
    ∃ (D : Sq n) (M : Frame n) (K : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ), A = D * M ∧ M * K = 1 := by
  let f := A.mulVecLin
  let t := f.rangeRestrict ∘ₗ B.mulVecLin
  have hi : Function.Injective t := by
    intro x y he
    have he' : (A*B).mulVecLin x = (A*B).mulVecLin y := by
      rw [mulVecLin_mul]
      exact congrArg Subtype.val he
    rw [h,mulVecLin_apply,mulVecLin_apply,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at he'
    exact smul_right_injective _ hp he'
  have hr : Module.finrank ℤ f.range = Module.finrank ℤ (Fin n → ℤ) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective f.range.subtype_injective)
      (LinearMap.finrank_le_finrank_of_injective hi)
  let e := LinearEquiv.ofFinrankEq _ _ hr
  let d := f.range.subtype ∘ₗ e.symm.toLinearMap
  let m := e.toLinearMap ∘ₗ f.rangeRestrict
  obtain ⟨k,hk⟩ := m.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp f.surjective_rangeRestrict))
  have hdm : d ∘ₗ m = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' d,LinearMap.toMatrix' m,LinearMap.toMatrix' k,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hdm]
    exact (Matrix.toMatrix'_mulVecLin _).symm
  · rw [← LinearMap.toMatrix'_comp,hk,LinearMap.toMatrix'_id]

theorem skew_triangulate (H : Sq n) (h : Hᵀ = -H) :
    ∃ U : Sq n, Uᵀ - U = H := by
  let U : Sq n := Matrix.of fun i j => if i < j then -H i j else 0
  refine ⟨U,?_⟩
  ext i j
  have hij : H j i = -H i j := congrArg (fun A => A i j) h
  rcases lt_trichotomy i j with hl|rfl|hl
  · simp [U,hl,hl.not_gt]
  · have he : H i i = 0 := by omega
    simp [U,he]
  · simp [U,hl,hl.not_gt,Function.swap,hij]

theorem skew_pair (T M : Frame n) :
    (T * J _ ℤ * Mᵀ)ᵀ = -(M * J _ ℤ * Tᵀ) := by
  rw [transpose_mul,transpose_mul,J_transpose,transpose_transpose,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc]

theorem complete_frame (M : Frame n) (K : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ)
    (h : M * K = (1 : Sq n)) (hz : M * J _ ℤ * Mᵀ = (0 : Sq n)) :
    ∃ δ : Sp n ℤ, δ.val.submatrix Sum.inr id = M := by
  let T := Kᵀ * J (Fin n) ℤ
  have ht : T * J _ ℤ * Mᵀ = -(1 : Sq n) := by
    rw [show T = Kᵀ * J (Fin n) ℤ from rfl,Matrix.mul_assoc Kᵀ,J_squared,Matrix.mul_neg,
      Matrix.mul_one,Matrix.neg_mul,← transpose_mul,h,transpose_one]
  have hm : M * J _ ℤ * Tᵀ = (1 : Sq n) := by
    have hh := skew_pair T M
    rw [ht,transpose_neg,transpose_one] at hh
    exact (neg_injective hh).symm
  obtain ⟨U,hu⟩ := skew_triangulate _ (skew_pair T T)
  let X := T + U*M
  have hxm : X * J _ ℤ * Mᵀ = -(1 : Sq n) := by
    unfold X
    rw [Matrix.add_mul,Matrix.add_mul,ht,Matrix.mul_assoc U,Matrix.mul_assoc U,
      hz,Matrix.mul_zero,add_zero]
  have hmx : M * J _ ℤ * Xᵀ = (1 : Sq n) := by
    unfold X
    rw [transpose_add,transpose_mul U M,Matrix.mul_add,hm,← Matrix.mul_assoc,hz,
      Matrix.zero_mul,add_zero]
  have hxx : X * J _ ℤ * Xᵀ = (0 : Sq n) := by
    rw [show X = T + U*M from rfl,Matrix.add_mul,Matrix.add_mul,
      Matrix.mul_assoc U,Matrix.mul_assoc U,hmx,Matrix.mul_one,
      transpose_add,transpose_mul U M,Matrix.mul_add,← Matrix.mul_assoc _ Mᵀ,ht,
      Matrix.neg_mul,Matrix.one_mul,← hu]
    abel
  refine ⟨⟨fromRows X M,SymplecticGroup.mem_iff.mpr ?_⟩,rfl⟩
  rw [fromRows_mul,transpose_fromRows,fromRows_mul_fromCols,hxx,hxm,hmx,hz]
  rfl

theorem cancel_frame {I : Type*} {D : Sq n} (hd : D.det ≠ 0)
    {X Y : Matrix (Fin n) I ℤ} (h : D * X = D * Y) : X = Y := by
  have he := congrArg (fun M => D.adjugate * M) h
  simp only [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at he
  ext i j
  exact mul_left_cancel₀ hd (show D.det * X i j = D.det * Y i j from
    congrArg (fun M => M i j) he)

theorem signed_split (A : Frame n) (B : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ)
    {p : ℤ} (hp : p ≠ 0) (h : A * B = p • (1 : Sq n)) :
    ∃ (D : Sq n) (M : Frame n) (K : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ),
      A = D * M ∧ M * K = 1 ∧ 0 < D.det := by
  obtain ⟨D,M,K,hA,hM⟩ := split_frame A B hp h
  have hd := congrArg Matrix.det h
  rw [hA,Matrix.mul_assoc,det_mul,det_smul,det_one,mul_one] at hd
  have hne : D.det ≠ 0 := left_ne_zero_of_mul (hd ▸ pow_ne_zero _ hp)
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · have hn : 0 < n := by
      by_contra! hn
      obtain rfl := Nat.eq_zero_of_le_zero hn
      simp at hneg
    let i : Fin n := ⟨0,hn⟩
    let P := diagonal (fun k : Fin n => if k = i then (-1 : ℤ) else 1)
    have hpp : P * P = 1 := by
      unfold P
      rw [diagonal_mul_diagonal,← diagonal_one]
      refine congrArg diagonal (funext fun k => ?_)
      split <;> simp
    have hpd : P.det = -1 := by simp [P,det_diagonal]
    refine ⟨D*P,P*M,K*P,?_,?_,?_⟩
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc D P P,hpp,Matrix.mul_one,hA]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc P M K,hM,Matrix.mul_one,hpp]
    · rw [det_mul,hpd,mul_neg_one]
      exact neg_pos.mpr hneg
  · exact ⟨D,M,K,hA,hM,hpos⟩

/-- Saturate and complete, preserving orientation even for a nonprimitive input. -/
theorem saturate (A : Frame n) (B : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ)
    {p : ℤ} (hp : p ≠ 0) (h : A * B = p • (1 : Sq n))
    (hz : A * J _ ℤ * Aᵀ = (0 : Sq n)) :
    ∃ (D : Sq n) (δ : Sp n ℤ), A = D * δ.val.submatrix Sum.inr id ∧ 0 < D.det := by
  obtain ⟨D,M,K,hA,hM,hd⟩ := signed_split A B hp h
  have hm : M * J _ ℤ * Mᵀ = (0 : Sq n) := by
    have he : D * (M * J _ ℤ * Mᵀ * Dᵀ) = D * 0 := by
      rw [hA,transpose_mul] at hz
      simpa only [Matrix.mul_assoc,Matrix.mul_zero] using hz
    have ht := congrArg Matrix.transpose (cancel_frame hd.ne' he)
    rw [transpose_mul,transpose_transpose,transpose_zero] at ht
    have he' := cancel_frame hd.ne' (ht.trans (Matrix.mul_zero D).symm)
    exact transpose_injective (he'.trans (transpose_zero).symm)
  obtain ⟨δ,hδ⟩ := complete_frame M K hM hm
  exact ⟨D,δ,by rw [hδ,hA],hd⟩

end RamifiedSiegelSeries.Spherical.Comparison

module

public import RamifiedSiegelSeries.GlobalCompareFrame
public import RamifiedSiegelSeries.GlobalCuspSeries

/-!
# Similitudes permute the oriented integral Plücker classes

The change of variables is performed using integral frames throughout.
The two positive determinants multiply to the n-th power of the multiplier.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Comparison
open Matrix

variable {n : ℕ}

def rows {R : Type*} (a : Mat n R) := a.submatrix Sum.inr id

theorem rows_mul {R : Type*} [CommRing R] (a b : Mat n R) :
    rows (a*b) = rows a * b := by
  ext i j
  simp [rows,Matrix.mul_apply]

theorem rows_right (γ : Sp n ℤ) :
    rows γ.val * (γ⁻¹).val.submatrix id Sum.inr = (1 : Sq n) := by
  have h : γ.val * (γ⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have he : rows γ.val * (γ⁻¹).val.submatrix id Sum.inr =
      (γ.val * (γ⁻¹).val).submatrix Sum.inr Sum.inr := by
    ext i j
    simp [rows,Matrix.mul_apply]
  rw [he,h]
  ext i j
  simp [Matrix.one_apply]

theorem rows_isotropic (γ : Sp n ℤ) :
    rows γ.val * J _ ℤ * (rows γ.val)ᵀ = (0 : Sq n) := by
  have he : rows γ.val * J _ ℤ * (rows γ.val)ᵀ =
      (γ.val * J _ ℤ * γ.valᵀ).submatrix Sum.inr Sum.inr := by
    rw [← rows_mul]
    ext i j
    simp [rows,Matrix.mul_apply]
  rw [he,SymplecticGroup.mem_iff.mp γ.property]
  rfl

theorem rows_congr (γ δ : Sp n ℤ) (h : plucker γ = plucker δ) :
    ∃ C : Sq n, C.det = 1 ∧ rows γ.val = C * rows δ.val := by
  have hc := (plucker_eq_or_neg_iff γ δ).mp (Or.inl h)
  have e := plucker_right (a := 1) (g := γ) (h := δ) (by rw [one_smul,h]) δ⁻¹
  rw [mul_inv_cancel,one_smul] at e
  refine ⟨(γ*δ⁻¹).val.toBlocks₂₂,(congrFun e Sum.inr).trans plucker_identity,?_⟩
  have he : rows ((γ*δ⁻¹).val * δ.val) = (γ*δ⁻¹).val.toBlocks₂₂ * rows δ.val := by
    ext i j
    have hz (k : Fin n) : (γ*δ⁻¹).val (Sum.inr i) (Sum.inl k) = 0 :=
      congrArg (fun A => A i k) hc
    simp only [rows,Matrix.mul_apply,submatrix_apply,id_eq,Fintype.sum_sum_type,hz,
      zero_mul,Finset.sum_const_zero,zero_add,Matrix.toBlocks₂₂,of_apply]
  change rows ((γ*δ⁻¹)*δ).val = _ at he
  rwa [inv_mul_cancel_right] at he

theorem rows_minor (δ : Sp n ℤ) (D : Sq n) (j : Choice n) :
    ((D * rows δ.val).submatrix id j).det = D.det * plucker δ j := by
  have he : (D * rows δ.val).submatrix id j = D * δ.val.submatrix Sum.inr j := by
    ext a b
    simp [rows,Matrix.mul_apply]
  rw [he,det_mul]
  rfl

theorem rows_unique {γ δ : Sp n ℤ} {D E : Sq n} (hd : 0 < D.det) (he : 0 < E.det)
    (h : D * rows γ.val = E * rows δ.val) : plucker γ = plucker δ := by
  have dvd {γ δ : Sp n ℤ} {D E : Sq n}
      (h : D * rows γ.val = E * rows δ.val) : E.det ∣ D.det := by
    have hm := congrArg (fun A => A * (γ⁻¹).val.submatrix id Sum.inr) h
    rw [Matrix.mul_assoc,rows_right,Matrix.mul_one,Matrix.mul_assoc] at hm
    exact ⟨_,(congrArg Matrix.det hm).trans (det_mul _ _)⟩
  have hd' := Int.dvd_antisymm hd.le he.le (dvd h.symm) (dvd h)
  funext j
  apply mul_left_cancel₀ hd.ne'
  rw [← rows_minor,h,rows_minor,hd']

structure Pair (n p : ℕ) where
  front : Mat n ℤ
  back : Mat n ℤ
  fb : front * back = (p:ℤ) • 1
  bf : back * front = (p:ℤ) • 1
  front_sim : front * J _ ℤ * frontᵀ = (p:ℤ) • J _ ℤ
  back_sim : back * J _ ℤ * backᵀ = (p:ℤ) • J _ ℤ
  pos : 0 < p

namespace Pair

variable {p : ℕ} (a : Pair n p) (v w : oriented n)

def swap : Pair n p :=
  ⟨a.back,a.front,a.bf,a.fb,a.back_sim,a.front_sim,a.pos⟩

def Step : Prop :=
  ∃ D : Sq n, 0 < D.det ∧ rows (liftFrame v).val * a.front = D * rows (liftFrame w).val

theorem exists_step : ∃ w : oriented n, a.Step v w := by
  let γ := liftFrame v
  let A := rows γ.val * a.front
  let B := a.back * (γ⁻¹).val.submatrix id Sum.inr
  have hr : A * B = (p:ℤ) • (1 : Sq n) := by
    unfold A B
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ a.front,a.fb,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,rows_right]
  have hz : A * J _ ℤ * Aᵀ = (0 : Sq n) := by
    unfold A
    rw [transpose_mul,Matrix.mul_assoc _ a.front,← Matrix.mul_assoc,
      Matrix.mul_assoc (rows γ.val) (a.front * _),a.front_sim,
      Matrix.mul_smul,Matrix.smul_mul,rows_isotropic,smul_zero]
  obtain ⟨D,δ,hA,hd⟩ := saturate A B (by exact_mod_cast a.pos.ne') hr hz
  let w : oriented n := ⟨plucker δ,δ,rfl⟩
  obtain ⟨C,hc,hδ⟩ := rows_congr δ (liftFrame w) (liftFrame_spec w).symm
  refine ⟨w,D*C,by rw [det_mul,hc,mul_one]; exact hd,?_⟩
  change A = _
  change A = D * rows δ.val at hA
  rw [hA,hδ,Matrix.mul_assoc]

theorem unique_step {u v w : oriented n} (h : a.Step u v) (k : a.Step u w) : v = w := by
  obtain ⟨D,hd,hD⟩ := h
  obtain ⟨E,he,hE⟩ := k
  exact Subtype.ext ((liftFrame_spec v).symm.trans
    ((rows_unique hd he (hD.symm.trans hE)).trans (liftFrame_spec w)))

theorem reverse {D : Sq n} (hd : 0 < D.det)
    (h : rows (liftFrame v).val * a.front = D * rows (liftFrame w).val) :
    ∃ E : Sq n, 0 < E.det ∧ D.det * E.det = (p:ℤ)^n ∧
      rows (liftFrame w).val * a.back = E * rows (liftFrame v).val := by
  let γ := liftFrame v
  let δ := liftFrame w
  let E := rows δ.val * a.back * (γ⁻¹).val.submatrix id Sum.inr
  have hm : D * (rows δ.val * a.back) = (p:ℤ) • rows γ.val := by
    rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc,a.fb,Matrix.mul_smul,Matrix.mul_one]
  have hde : D * E = (p:ℤ) • (1 : Sq n) := by
    unfold E
    rw [← Matrix.mul_assoc,hm,Matrix.smul_mul,rows_right]
  have hdet := congrArg Matrix.det hde
  rw [det_mul,det_smul,det_one,mul_one,Fintype.card_fin] at hdet
  refine ⟨E,?_,hdet,cancel_frame hd.ne' ?_⟩
  · have hh : 0 < D.det * E.det := by
      rw [hdet]
      exact pow_pos (by exact_mod_cast a.pos) _
    exact pos_of_mul_pos_right hh hd.le
  · rw [hm,← Matrix.mul_assoc,hde,Matrix.smul_mul,Matrix.one_mul]

theorem step_swap (h : a.Step v w) : a.swap.Step w v := by
  obtain ⟨D,hd,hD⟩ := h
  obtain ⟨E,he,_,hE⟩ := a.reverse v w hd hD
  exact ⟨E,he,hE⟩

def perm : Equiv.Perm (oriented n) where
  toFun u := (a.exists_step u).choose
  invFun u := (a.swap.exists_step u).choose
  left_inv u := a.swap.unique_step (a.swap.exists_step _).choose_spec
    (a.step_swap _ _ (a.exists_step u).choose_spec)
  right_inv u := a.unique_step (a.exists_step _).choose_spec
    (a.swap.step_swap _ _ (a.swap.exists_step u).choose_spec)

theorem perm_step : a.Step v (a.perm v) := (a.exists_step v).choose_spec

end Pair

end RamifiedSiegelSeries.Spherical.Comparison

module

public import RamifiedSiegelSeries.Neighbour
public import RamifiedSiegelSeries.WeylStabilizer
public import RamifiedSiegelSeries.RankOneMatrix
public import Mathlib.LinearAlgebra.Matrix.Swap

/-! # Changes of basis for the degree-one correspondence

A Levi factor preserving the tail of the partial Weyl element acts by a
parabolic factor on its left. The Weyl stabilizer identity cancels the
two determinant characters, so we can move a pivot to the boundary. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Adjacent
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {a d : Matrix (Fin n) (Fin n) O}

private theorem conjugate (had : aᵀ * d = 1) (v w : Fin n → O) (b : O) :
    neighbour (d *ᵥ v) (a *ᵥ w) b =
    fromBlocks a 0 0 d * neighbour v w b * fromBlocks dᵀ 0 0 aᵀ := by
  have hda : dᵀ * a = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose had
  simp only [neighbour, fromBlocks_multiply, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, mul_eq_one_comm.mp had,
    mul_eq_one_comm.mp hda, zero_mulVec, zero_vecMulVec, smul_zero, neg_zero, sub_zero]

private theorem parab (i : Fin (n+1))
    (ha : ∀ j k : Fin n, n ≤ j.val+i.val → k.val+i.val < n → a j k = 0)
    (hd : ∀ j k : Fin n, j.val+i.val < n → n ≤ k.val+i.val → d j k = 0)
    (hs : fromBlocks a 0 0 d ∈ symplecticGroup (Fin n) O) :
    ∃ A B D, fromBlocks A B 0 D ∈ symplecticGroup (Fin n) O ∧
      fromBlocks A B 0 D * weyl O i = weyl O i * fromBlocks a 0 0 d := by
  let P := weyl O i * fromBlocks a 0 0 d * (weyl O i)⁻¹
  have hW := weyl_symplectic O i
  have hp : P ∈ symplecticGroup (Fin n) O := mul_mem (mul_mem hW hs) (long_inv_mem hW)
  have hz : P.toBlocks₂₁ = 0 := by
    unfold P weyl
    unfold weyl at hW
    dsimp only at hW ⊢
    rw [long_block_inv hW, fromBlocks_multiply, fromBlocks_multiply,
      toBlocks_fromBlocks₂₁]
    simp only [Matrix.mul_zero, add_zero, zero_add, transpose_sub, transpose_one,
      diagonal_transpose, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul]
    ext j k
    by_cases hj : j.val + i.val < n <;> by_cases hk : k.val + i.val < n <;>
      simp [diagonal_mul, mul_diagonal, hj, hk]
    · exact hd j k hj (not_lt.mp hk)
    · exact ha j k (not_lt.mp hj) hk
  refine ⟨P.toBlocks₁₁, P.toBlocks₁₂, P.toBlocks₂₂, ?_, ?_⟩
  · rwa [← hz, fromBlocks_toBlocks]
  · conv_lhs => rw [← hz, fromBlocks_toBlocks]
    unfold P
    rw [Matrix.mul_assoc, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hW),
      Matrix.mul_one]

variable [IsLocalRing O]

private theorem basis (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hχ : TameQuadratic π χ) (i : Fin (n+1)) (had : aᵀ * d = 1)
    (ha : ∀ j k : Fin n, n ≤ j.val+i.val → k.val+i.val < n → a j k = 0)
    (hd : ∀ j k : Fin n, j.val+i.val < n → n ≤ k.val+i.val → d j k = 0)
    (v w : Fin n → O) (b : O) :
    f ((weyl O i * neighbour (d *ᵥ v) (a *ᵥ w) b).map (algebraMap O F)) =
      f ((weyl O i * neighbour v w b).map (algebraMap O F)) := by
  have hs : fromBlocks a 0 0 d ∈ symplecticGroup (Fin n) O := by
    simp [SymplecticGroup.fromBlocks_mem_iff, had]
  have hs' := long_inv_mem hs
  have he := long_block_inv hs
  rw [transpose_zero, neg_zero] at he
  rw [he] at hs'
  obtain ⟨A,B,D,hP,hw⟩ := parab i ha hd hs
  have hdet := weyl_stabilizer hp.not_isUnit hχ.unitParameter hχ.2.1 hχ.2.2.1 i hP hs'
    (by simp) (by rw [hw, ← he, Matrix.mul_assoc,
      mul_nonsing_inv _ (SymplecticGroup.symplectic_det hs), Matrix.mul_one])
  have hP' := SymplecticGroup.map_mem hP (algebraMap O F)
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)] at hP'
  rw [conjugate had, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hw,
      Matrix.mul_assoc _ (weyl O i), Matrix.map_mul, hf.2.2 _ _ _ _ hs' (by simp),
      Matrix.map_mul, fromBlocks_map, Matrix.map_zero _ (map_zero _), hf.2.1 _ _ _ hP',
      ← RingHom.mapMatrix_apply _ D, ← RingHom.map_det, mul_left_comm,
      ← mul_assoc, hdet, one_mul]

private theorem pivot (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hχ : TameQuadratic π χ) {v w : Fin n → O} (hw : v ⬝ᵥ w = 1)
    {l : Fin n} (hs : ∀ j, j ≠ l → w j = 0) (i : Fin (n+1))
    (hv : n ≤ l.val+i.val → ∀ j : Fin n, j.val+i.val < n → v j = 0) (b : O) :
    f ((weyl O i * neighbour v w b).map (algebraMap O F)) =
      f ((weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) b).map (algebraMap O F)) := by
  let e : Fin n → O := Pi.single l 1
  let u := v - e
  let d := 1 + vecMulVec u e
  let a := 1 - vecMulVec w u
  have he : w + (w ⬝ᵥ u) • e = e := by
    ext j
    by_cases hj : j = l
    · subst j
      simp [u, e, dotProduct_sub, dotProduct_comm w v, hw]
    · simp [e, hj, hs j hj]
  have had : aᵀ * d = 1 := by
    rw [show a = 1 - vecMulVec w u from rfl, transpose_sub, transpose_one, transpose_vecMulVec,
      Matrix.sub_mul, Matrix.one_mul, show d = 1 + vecMulVec u e from rfl, Matrix.mul_add,
      Matrix.mul_one, vecMulVec_mul_vecMulVec, ← vecMulVec_add, he, add_sub_cancel_right]
  have hdv : d *ᵥ e = v := by
    rw [show d = 1 + vecMulVec u e from rfl, add_mulVec, one_mulVec, vecMulVec_mulVec]
    simp [e, u]
  have haw : a *ᵥ e = w := by
    have hh : dᵀ *ᵥ w = e := by
      rw [mulVec_transpose, show d = 1 + vecMulVec u e from rfl, vecMul_add, vecMul_one,
        vecMul_vecMulVec, he]
    have hda : a * dᵀ = 1 := by
      simpa only [transpose_mul, transpose_transpose, transpose_one] using
        congrArg transpose (mul_eq_one_comm.mp had)
    rw [← hh, mulVec_mulVec, hda, one_mulVec]
  have hz (j k : Fin n) (hj : j.val + i.val < n) (hk : n ≤ k.val + i.val) :
      u j = 0 ∨ k ≠ l := by
    by_cases h : k = l
    · subst k
      exact .inl (by simp [u, e, hv hk j hj, show j ≠ l by omega])
    · exact .inr h
  have ha (j k : Fin n) (hj : n ≤ j.val+i.val) (hk : k.val+i.val < n) : a j k = 0 := by
    rw [show a = 1 - vecMulVec w u from rfl, Matrix.sub_apply, Matrix.one_apply_ne (by omega),
      vecMulVec_apply]
    rcases hz k j hk hj with hu | hj'
    · rw [hu, mul_zero, sub_zero]
    · rw [hs _ hj', zero_mul, sub_zero]
  have hd (j k : Fin n) (hj : j.val+i.val < n) (hk : n ≤ k.val+i.val) : d j k = 0 := by
    rw [show d = 1 + vecMulVec u e from rfl, Matrix.add_apply, Matrix.one_apply_ne (by omega),
      vecMulVec_apply]
    rcases hz j k hj hk with hu | hk'
    · rw [hu, zero_mul, zero_add]
    · simp [e, hk']
  have H := basis hf hp hχ i had ha hd e e b
  rwa [hdv, haw] at H

private theorem exchange (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hχ : TameQuadratic π χ) (i : Fin (n+1)) (l m : Fin n)
    (hl : l.val+i.val < n ↔ m.val+i.val < n) (b : O) :
    f ((weyl O i * neighbour (Pi.single l 1) (Pi.single l 1) b).map (algebraMap O F)) =
      f ((weyl O i * neighbour (Pi.single m 1) (Pi.single m 1) b).map (algebraMap O F)) := by
  let S := Matrix.swap O l m
  have hz (j k : Fin n) (h : ¬ (j.val+i.val < n ↔ k.val+i.val < n)) : S j k = 0 := by
    unfold S
    rw [← Matrix.mul_one (Matrix.swap O l m)]
    by_cases hj : j = l
    · subst j
      rw [swap_mul_apply_left, Matrix.one_apply_ne (by omega)]
    by_cases hj' : j = m
    · subst j
      rw [swap_mul_apply_right, Matrix.one_apply_ne (by omega)]
    rw [swap_mul_of_ne hj hj', Matrix.one_apply_ne (by omega)]
  have he : S *ᵥ Pi.single m 1 = Pi.single l 1 := by
    ext j
    rw [show S = Matrix.swap O l m from rfl, swap_mulVec, Function.comp_apply, Pi.single_apply,
      Pi.single_apply]
    simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hSS : Sᵀ * S = 1 := by simp only [S, transpose_swap, swap_mul_self]
  have H := basis hf hp hχ i hSS (fun j k hj hk => hz j k (by omega))
    (fun j k hj hk => hz j k (by omega)) (Pi.single m 1) (Pi.single m 1) b
  rwa [he] at H

theorem boundary (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hχ : TameQuadratic π χ) {v w : Fin n → O} (hw : v ⬝ᵥ w = 1)
    {l : Fin n} (hs : ∀ j, j ≠ l → w j = 0) (i : Fin (n+1))
    (hv : n ≤ l.val+i.val → ∀ j : Fin n, j.val+i.val < n → v j = 0)
    (m : Fin n) (hl : l.val+i.val < n ↔ m.val+i.val < n) (b : O) :
    f ((weyl O i * neighbour v w b).map (algebraMap O F)) =
      f ((weyl O i * neighbour (Pi.single m 1) (Pi.single m 1) b).map (algebraMap O F)) :=
  (pivot hf hp hχ hw hs i hv b).trans (exchange hf hp hχ i l m hl b)

end RamifiedSiegelSeries.Local.Adjacent

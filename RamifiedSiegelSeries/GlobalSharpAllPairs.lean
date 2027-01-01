module

public import RamifiedSiegelSeries.GlobalSharpMatrixPair
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Full-rank symmetric pairs without primitivity

Choose a primitive representative by saturation. After the basis of the
saturation is fixed, the unsaturated lattice is recorded by a finite-index
sublattice of ℤⁿ. This gives an injection on the quotient by GL(n,ℤ).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Comparison

variable {n : ℕ}

/-- A full-rank integral symmetric pair, possibly imprimitive. -/
structure IntegralPair (n : ℕ) where
  C : Sq n
  D : Sq n
  symm : C * Dᵀ = D * Cᵀ
  full : (fromCols C D).rank = n

namespace IntegralPair

def basisSetoid (n : ℕ) : Setoid (IntegralPair n) where
  r p q := ∃ U : (Sq n)ˣ, q.C = U.val * p.C ∧ q.D = U.val * p.D
  iseqv := by
    constructor
    · intro p
      exact ⟨1,by simp,by simp⟩
    · rintro p q ⟨U,hC,hD⟩
      exact ⟨U⁻¹,by rw [hC,← Matrix.mul_assoc,U.inv_mul,Matrix.one_mul],
        by rw [hD,← Matrix.mul_assoc,U.inv_mul,Matrix.one_mul]⟩
    · rintro p q r ⟨U,hC,hD⟩ ⟨V,hC',hD'⟩
      exact ⟨V*U,by rw [hC',hC,← Matrix.mul_assoc]; rfl,
        by rw [hD',hD,← Matrix.mul_assoc]; rfl⟩

abbrev Classes (n : ℕ) := Quotient (basisSetoid n)

def ofPrimitive (p : CoprimePair n) : IntegralPair n :=
  ⟨p.C,p.D,p.symm,p.full_rank⟩

def primitiveEmbedding : CoprimePair.Classes n ↪ Classes n where
  toFun p := Quotient.mk (basisSetoid n) (ofPrimitive p.out)
  inj' := by
    intro p q h
    have h' : (basisSetoid n).r (ofPrimitive p.out) (ofPrimitive q.out) := Quotient.exact h
    have he : (CoprimePair.basisSetoid n).r p.out q.out := h'
    exact (Quotient.out_eq p).symm.trans ((Quotient.sound he).trans (Quotient.out_eq q))

private theorem inverse_scaled (M : Frame n) (h : M.rank = n) :
    ∃ (d : ℤ) (K : Matrix (Fin n ⊕ Fin n) (Fin n) ℤ), d ≠ 0 ∧ M * K = d • (1 : Sq n) := by
  let L := M.mulVecLin.range
  have hr : Module.finrank ℤ L = Module.finrank ℤ (Fin n → ℤ) := by
    rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,h]
  have : Finite ((Fin n → ℤ) ⧸ L) := (Submodule.finiteQuotient_iff L).mpr hr
  let d := L.toAddSubgroup.index
  have hd : d ≠ 0 := (Nat.card_pos (α := (Fin n → ℤ) ⧸ L)).ne'
  have col (i : Fin n) : ∃ y, M *ᵥ y = d • (1 : Sq n).col i :=
    L.toAddSubgroup.nsmul_index_mem ((1 : Sq n).col i)
  choose k hk using col
  refine ⟨d,Matrix.of fun i j => k j i,Int.natCast_ne_zero.mpr hd,?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  ext i j
  exact congrFun (hk j) i

theorem decomposition (p : IntegralPair n) :
    ∃ (q : CoprimePair.Classes n) (U : Sq n), U.det ≠ 0 ∧
      p.C = U * q.out.C ∧ p.D = U * q.out.D := by
  obtain ⟨d,K,hd,hK⟩ := inverse_scaled _ p.full
  have hz : fromCols p.C p.D * J _ ℤ * (fromCols p.C p.D)ᵀ = (0 : Sq n) := by
    simp only [J,fromCols_mul_fromBlocks,Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,
      zero_add,add_zero,transpose_fromCols,fromCols_mul_fromRows,Matrix.neg_mul,p.symm,
      add_neg_cancel]
  obtain ⟨V,g,hg,hV⟩ := saturate _ _ hd hK hz
  let q : CoprimePair.Classes n := Quotient.mk _ (CoprimePair.bottom g)
  have he : (CoprimePair.basisSetoid n).r q.out (CoprimePair.bottom g) :=
    Quotient.exact (Quotient.out_eq q)
  obtain ⟨W,hC,hD⟩ := he
  have hv : fromCols p.C p.D = fromCols (V * (CoprimePair.bottom g).C)
      (V * (CoprimePair.bottom g).D) := by
    rw [hg,← mul_fromCols]
    exact congrArg (fun A : Frame n => V * A) (fromCols_toCols (g.val.submatrix Sum.inr id)).symm
  refine ⟨q,V * W.val,?_,?_⟩
  · rw [det_mul]
    exact mul_ne_zero hV.ne' ((Matrix.isUnit_iff_isUnit_det _).mp W.isUnit).ne_zero
  · rw [hC,hD,← Matrix.mul_assoc,← Matrix.mul_assoc] at hv
    exact ⟨congrArg (fun A : Frame n => A.submatrix id Sum.inl) hv,
      congrArg (fun A : Frame n => A.submatrix id Sum.inr) hv⟩

abbrev Lattice (n : ℕ) :=
  {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index ≠ 0}

def rowsOf (U : Sq n) := Uᵀ.mulVecLin.range

theorem index_rows {U : Sq n} (hU : U.det ≠ 0) :
    (rowsOf U).toAddSubgroup.index = U.det.natAbs := by
  let f := Uᵀ.mulVecLin
  have hi : Function.Injective f :=
    Matrix.mulVec_injective_of_det_ne_zero (by rw [det_transpose]; exact hU)
  let e := LinearEquiv.ofInjective f hi
  have he : (LinearMap.det f).natAbs = Nat.card ((Fin n → ℤ) ⧸ f.range) :=
    Submodule.natAbs_det_equiv _ e
  change Nat.card ((Fin n → ℤ) ⧸ f.range) = _
  rw [← he,Matrix.det_mulVecLin,det_transpose]

private theorem row_change {U V : Sq n} (hU : U.det ≠ 0) (hV : V.det ≠ 0)
    (h : rowsOf U = rowsOf V) : ∃ W : (Sq n)ˣ, V = W.val * U := by
  have col (i : Fin n) : ∃ y, y ᵥ* U = V i := by
    have hm : V i ∈ rowsOf V := by
      refine ⟨Pi.single i 1,?_⟩
      rw [mulVecLin_apply,mulVec_transpose,single_one_vecMul]
      rfl
    rw [← h] at hm
    obtain ⟨y,hy⟩ := hm
    exact ⟨y,by rw [← mulVec_transpose]; exact hy⟩
  choose w hw using col
  let W := Matrix.of w
  have he : V = W * U := by
    ext i j
    exact (congrFun (hw i) j).symm
  have ha : V.det.natAbs = U.det.natAbs := by
    rw [← index_rows hV,← index_rows hU,h]
  rw [he,det_mul,Int.natAbs_mul] at ha
  have hu : IsUnit W.det := Int.isUnit_iff_natAbs_eq.mpr
    (Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.mpr hU) (ha.trans (one_mul _).symm))
  obtain ⟨A,hA⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  exact ⟨A,by rw [hA,he]⟩

def primitivePart (p : Classes n) : CoprimePair.Classes n := (decomposition p.out).choose
def factor (p : Classes n) : Sq n := (decomposition p.out).choose_spec.choose

theorem factor_spec (p : Classes n) :
    (factor p).det ≠ 0 ∧ p.out.C = factor p * (primitivePart p).out.C ∧
      p.out.D = factor p * (primitivePart p).out.D :=
  (decomposition p.out).choose_spec.choose_spec

def sublattice (p : Classes n) : Lattice n :=
  ⟨rowsOf (factor p),by
    rw [index_rows (factor_spec p).1]
    exact Int.natAbs_ne_zero.mpr (factor_spec p).1⟩

def encode : Classes n ↪ CoprimePair.Classes n × Lattice n where
  toFun p := (primitivePart p,sublattice p)
  inj' := by
    intro p q he
    have hp : primitivePart p = primitivePart q := congrArg Prod.fst he
    have hL : rowsOf (factor p) = rowsOf (factor q) :=
      congrArg (fun a : CoprimePair.Classes n × Lattice n => a.2.val) he
    obtain ⟨W,hW⟩ := row_change (factor_spec p).1 (factor_spec q).1 hL
    have h : (basisSetoid n).r p.out q.out := by
      refine ⟨W,?_⟩
      rw [(factor_spec p).2.1,(factor_spec p).2.2,(factor_spec q).2.1,
        (factor_spec q).2.2,hW,hp,Matrix.mul_assoc,Matrix.mul_assoc]
      exact ⟨rfl,rfl⟩
    exact (Quotient.out_eq p).symm.trans ((Quotient.sound h).trans (Quotient.out_eq q))

end IntegralPair
end RamifiedSiegelSeries.Spherical

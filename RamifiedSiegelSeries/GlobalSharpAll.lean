module

public import RamifiedSiegelSeries.GlobalSharpAllPairs
public import RamifiedSiegelSeries.GlobalSharpConvergence
public import RamifiedSiegelSeries.GlobalSharpSub
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolute convergence with primitivity dropped

The primitive series is a subseries. For the converse, the index of the
sublattice in its saturation scales the determinant norm. An injection
into the product of both index sets gives a summable majorant.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Complex IntegralPair

variable {n : ℕ} (z : SiegelPoint n)

def allDenominator : Classes n → ℝ :=
  Quotient.lift (fun p : IntegralPair n =>
    ‖(GlobalHecke.emb.mapMatrix p.C * z.Z + GlobalHecke.emb.mapMatrix p.D).det‖) (by
    rintro p q ⟨U,hC,hD⟩
    have hunit : ‖GlobalHecke.emb U.val.det‖ = 1 := by
      rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit) with h|h <;>
        simp [h]
    rw [hC,hD,map_mul,map_mul,Matrix.mul_assoc,← Matrix.mul_add,det_mul,norm_mul,
      ← RingHom.map_det,hunit,one_mul])

theorem allDenominator_mk (p : IntegralPair n) :
    z.allDenominator (Quotient.mk (basisSetoid n) p) =
      ‖(GlobalHecke.emb.mapMatrix p.C * z.Z + GlobalHecke.emb.mapMatrix p.D).det‖ := rfl

theorem allDenominator_primitive (p : CoprimePair.Classes n) :
    z.allDenominator (primitiveEmbedding p) = z.matrixDenominator p := by
  exact congrArg z.matrixDenominator (Quotient.out_eq p)

theorem allDenominator_factor (p : Classes n) :
    z.allDenominator p = z.matrixDenominator (primitivePart p) *
      ((sublattice p).val.toAddSubgroup.index : ℝ) := by
  have he := factor_spec p
  have hp : z.allDenominator p =
      ‖(GlobalHecke.emb.mapMatrix p.out.C * z.Z +
        GlobalHecke.emb.mapMatrix p.out.D).det‖ :=
    congrArg z.allDenominator (Quotient.out_eq p).symm
  have hq : z.matrixDenominator (primitivePart p) =
      ‖(GlobalHecke.emb.mapMatrix (primitivePart p).out.C * z.Z +
        GlobalHecke.emb.mapMatrix (primitivePart p).out.D).det‖ :=
    congrArg z.matrixDenominator (Quotient.out_eq (primitivePart p)).symm
  have hi : (sublattice p).val.toAddSubgroup.index = (factor p).det.natAbs := index_rows he.1
  rw [hp,hq,hi,he.2.1,he.2.2,map_mul,map_mul,Matrix.mul_assoc,← Matrix.mul_add,
    det_mul,norm_mul,← RingHom.map_det,GlobalHecke.emb,Int.coe_castRingHom,
    Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs,mul_comm]

theorem allDenominator_pos (p : Classes n) : 0 < z.allDenominator p := by
  rw [allDenominator_factor]
  exact mul_pos (z.matrixDenominator_pos _) (Nat.cast_pos.mpr <| Nat.pos_of_ne_zero
    (sublattice p).property)

/-- The real positive series over all full-rank symmetric pairs. -/
theorem sharp_all_matrix_real_iff (hn : 0 < n) (σ : ℝ) :
    (Summable fun p => z.allDenominator p ^ (-σ)) ↔ (n:ℝ)+1 < σ := by
  constructor
  · intro h
    apply (z.sharp_matrix_real_iff hn σ).mp
    simpa only [Function.comp_def,allDenominator_primitive] using
      h.comp_injective primitiveEmbedding.injective
  · intro h
    have hh := ((z.sharp_matrix_real_iff hn σ).mpr h).mul_of_nonneg
      (sublattice_summable h) (fun p => Real.rpow_nonneg (z.matrixDenominator_pos p).le _)
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine (hh.comp_injective encode.injective).congr fun p => ?_
    rw [allDenominator_factor,Real.mul_rpow (z.matrixDenominator_pos _).le
      (Nat.cast_nonneg _)]
    rfl

/-- The summand |det(CZ+D)|^(-s), without primitivity. -/
def allMatrixTerm (s : ℂ) (p : Classes n) : ℂ :=
  (z.allDenominator p : ℂ)^(-s)

theorem sharp_all_matrix_absolute_iff (hn : 0 < n) (s : ℂ) :
    (Summable fun p => ‖z.allMatrixTerm s p‖) ↔ (n:ℝ)+1 < s.re := by
  have h (p : Classes n) : ‖z.allMatrixTerm s p‖ = z.allDenominator p ^ (-s.re) := by
    rw [allMatrixTerm,norm_cpow_eq_rpow_re_of_pos (z.allDenominator_pos p),neg_re]
  simp only [h,z.sharp_all_matrix_real_iff hn]

theorem sharp_all_matrix_iff (hn : 0 < n) (s : ℂ) :
    Summable (z.allMatrixTerm s) ↔ (n:ℝ)+1 < s.re :=
  summable_norm_iff.symm.trans (z.sharp_all_matrix_absolute_iff hn s)

theorem allMatrix_all_degrees (s : ℂ) :
    Summable (z.allMatrixTerm s) ↔ n = 0 ∨ (n:ℝ)+1 < s.re := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have : Subsingleton (IntegralPair 0) := by
      constructor
      rintro ⟨C,D,_,_⟩ ⟨E,F,_,_⟩
      have h : C = E := by ext i; exact isEmptyElim i
      have k : D = F := by ext i; exact isEmptyElim i
      subst E F
      rfl
    have : Finite (Classes 0) :=
      Finite.of_surjective _ (Quotient.mk_surjective (s := basisSetoid 0))
    let := Fintype.ofFinite (Classes 0)
    exact iff_of_true (hasSum_fintype _).summable (Or.inl rfl)
  · simp [hn.ne',z.sharp_all_matrix_iff hn]

end RamifiedSiegelSeries.Spherical.SiegelPoint

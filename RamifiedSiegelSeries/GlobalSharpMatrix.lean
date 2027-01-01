module

public import RamifiedSiegelSeries.GlobalSharpMatrixPair
public import RamifiedSiegelSeries.GlobalSiegelDenominator
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Classical absolute determinant series

The real variable in the denominator is the norm of the complex determinant,
with no power of det(Im Z). Reindexing by parabolic cosets multiplies the
summand by det(Im Z)^(s/2) and changes the exponent from s to s/2.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Complex CoprimePair

variable {n : ℕ} (z : SiegelPoint n)

/-- The determinant norm is invariant under simultaneous change of basis. -/
def matrixDenominator : Classes n → ℝ :=
  Quotient.lift (fun p : CoprimePair n =>
    ‖(GlobalHecke.emb.mapMatrix p.C * z.Z + GlobalHecke.emb.mapMatrix p.D).det‖) (by
    rintro p q ⟨U,hC,hD⟩
    have hunit : ‖GlobalHecke.emb U.val.det‖ = 1 := by
      rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit) with h|h <;>
        simp [h]
    rw [hC,hD,map_mul,map_mul,Matrix.mul_assoc,← Matrix.mul_add,det_mul,norm_mul,
      ← RingHom.map_det,hunit,one_mul])

theorem matrixDenominator_mk (p : CoprimePair n) :
    z.matrixDenominator (Quotient.mk (basisSetoid n) p) =
      ‖(GlobalHecke.emb.mapMatrix p.C * z.Z + GlobalHecke.emb.mapMatrix p.D).det‖ := rfl

theorem matrixDenominator_coset (c : Coset n) :
    z.matrixDenominator (cosetEquiv c) = ‖(GlobalHecke.bot c.out.val z.Z).det‖ := rfl

theorem matrixDenominator_pos (p : Classes n) : 0 < z.matrixDenominator p := by
  obtain ⟨c,rfl⟩ := cosetEquiv.surjective p
  rw [matrixDenominator_coset]
  exact norm_pos_iff.mpr (z.bot_ne _)

/-- The summand |det(C Z + D)|^(-s) on primitive symmetric pairs modulo GL(n,ℤ). -/
def matrixTerm (s : ℂ) (p : Classes n) : ℂ :=
  (z.matrixDenominator p : ℂ)^(-s)

theorem norm_matrixTerm (s : ℂ) (p : Classes n) :
    ‖z.matrixTerm s p‖ = z.matrixDenominator p ^ (-s.re) := by
  rw [matrixTerm,norm_cpow_eq_rpow_re_of_pos (z.matrixDenominator_pos p),neg_re]

theorem absolute_matrix_iff (s : ℂ) :
    (Summable fun p => z.matrixDenominator p ^ (-s.re)) ↔ Summable (z.matrixTerm s) := by
  simp_rw [← z.norm_matrixTerm s]
  exact summable_norm_iff

theorem matrixTerm_coset (s : ℂ) (c : Coset n) :
    (z.Y.det : ℂ)^(s/2) * z.matrixTerm s (cosetEquiv c) =
      (volSq c.out z.lift : ℂ)^(-(s/2)) := by
  rw [matrixTerm,matrixDenominator_coset,z.classical_term c.out,
    show 2 * (s/2) = s by ring,cpow_neg,← div_eq_mul_inv]

/-- Exact equivalence of convergence for every complex parameter, including
the boundary. No half-plane assumption is used for this reindexing. -/
theorem summable_matrix_iff (s : ℂ) :
    Summable (z.matrixTerm s) ↔
      Summable fun c : Coset n => (volSq c.out z.lift : ℂ)^(-(s/2)) := by
  have h : (z.Y.det : ℂ)^(s/2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr z.pos.det_pos.ne'))
  rw [← cosetEquiv.summable_iff,← summable_mul_left_iff h]
  simp only [Function.comp_apply,matrixTerm_coset]

theorem matrixSeries_eq (hn : 0 < n) {s : ℂ} (hs : s/2 ∈ domain n) :
    (z.Y.det : ℂ)^(s/2) * ∑' p, z.matrixTerm s p = series z.lift (s/2) := by
  rw [series_eq_cosets _ hn hs,← cosetEquiv.tsum_eq (z.matrixTerm s),← tsum_mul_left]
  exact tsum_congr (z.matrixTerm_coset s)

end RamifiedSiegelSeries.Spherical.SiegelPoint

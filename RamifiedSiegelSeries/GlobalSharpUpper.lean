module

public import RamifiedSiegelSeries.GlobalSharpBasic
public import RamifiedSiegelSeries.GlobalSharpIndex
public import RamifiedSiegelSeries.GlobalSharpCover
public import RamifiedSiegelSeries.GlobalSharpSum

/-!
# Sharp convergence for all positive definite Plücker metrics

An oriented tuple is encoded by one of finitely many charts, a sign and
a bounded rational symmetric matrix. Its denominator index is controlled
by a linear functional on the original Plücker coordinates.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Finset
variable {n : ℕ} {H : Matrix (Choice n) (Choice n) ℝ}

namespace Chart

private theorem minor {g : Sp n ℤ} (h : delta g ≠ 0) (j : Choice n) :
    (plucker g j : ℚ) = (delta g : ℚ) * ((fromCols (graph g) 1).submatrix id j).det := by
  have he : rat.mapMatrix (g.val.submatrix Sum.inr j) =
      D g * ((fromCols (graph g) 1).submatrix id j) := by
    have hf : fromCols (C g) (D g) = D g * fromCols (graph g) 1 := by
      rw [mul_fromCols,factor h,Matrix.mul_one]
    have hm := congrArg (fun A => A.submatrix id j) hf
    rw [submatrix_mul _ _ _ id _ Function.bijective_id] at hm
    change _ = (D g).submatrix id id * _
    rw [← hm]
    ext i k
    change (rat (g.val (.inr i) (j k))) = fromCols (C g) (D g) i (j k)
    cases j k <;> rfl
  rw [plucker,← detD,← det_mul,← he,← RingHom.map_det]
  rfl

private theorem recover {g g' : Sp n ℤ} (h : delta g ≠ 0) (h' : delta g' ≠ 0)
    (e : graph g = graph g') (hs : decide (0 < delta g) = decide (0 < delta g')) :
    plucker g = plucker g' := by
  have ha := graph_index h
  rw [e,graph_index h'] at ha
  have hd : delta g = delta g' := by
    simp only [decide_eq_decide] at hs
    omega
  funext j
  apply Int.cast_injective (α := ℚ)
  rw [minor h,minor h',e,hd]


private def size (t : Sp n ℤ) : ℝ := 1 + ∑ i, |(test t i : ℝ)|

private theorem size_pos (t : Sp n ℤ) : 0 < size t := by unfold size; positivity

private theorem size_bound (g t : Sp n ℤ) :
    ((delta (g*t)).natAbs : ℝ) ≤ size t * ‖realVec (plucker g)‖ := by
  rw [Nat.cast_natAbs,Int.cast_abs,translate,dotProduct,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold size
  rw [add_mul,sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun i _ => ?_)
  rw [Int.cast_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (realVec (plucker g)) i) (abs_nonneg _)

private theorem comparison (hH : H.PosDef) (t : Sp n ℤ) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : Sp n ℤ, delta (g*t) ≠ 0 →
      height H (plucker g) ^ (-a) ≤
        K * ((delta (g*t)).natAbs : ℝ) ^ (-(2*a)) := by
  obtain ⟨c,hc,hb⟩ := height_lower_bound hH
  have hp := size_pos t
  refine ⟨(c / size t ^ 2)^(-a),by positivity,fun g hd => ?_⟩
  have hm : 0 < ((delta (g*t)).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hd
  rw [show -(2*a) = ((2:ℕ) : ℝ) * (-a) by push_cast; ring,
    Real.rpow_natCast_mul hm.le,← Real.mul_rpow (by positivity) (sq_nonneg _)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr ha.le)
  refine le_trans ?_ (hb _)
  calc
    _ ≤ c / size t ^ 2 * (size t * ‖realVec (plucker g)‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (size_bound _ _) 2) (by positivity)
    _ = _ := by field_simp

end Chart

open Chart

/-- Sharp majorant on the oriented image (not the full ambient lattice). -/
theorem sharp_sufficient (hH : H.PosDef) {a : ℝ} (ha : ((n:ℝ)+1)/2 < a) :
    Summable (fun v : oriented n => height H v.val ^ (-a)) := by
  classical
  have ha' : 0 < a := lt_trans (by positivity) ha
  obtain ⟨T,B,covering⟩ := cover n
  choose g hg using (fun v : oriented n => v.property)
  choose t ht hd hb using (fun v : oriented n => covering (g v))
  let chart (v : oriented n) : ↥T := ⟨t v,ht v⟩
  let frame (v : oriented n) := g v * t v
  let R (v : oriented n) : Box n B :=
    ⟨graph (frame v),graph_symm (hd v),hb v,by
      rw [graph_index (hd v)]; exact Int.natAbs_ne_zero.mpr (hd v)⟩
  let code (v : oriented n) : (↥T × Bool) × Box n B :=
    ((chart v,decide (0 < delta (frame v))),R v)
  have hinj : Function.Injective code := by
    intro v w e
    have he := congrArg Prod.fst e
    have he' : t v = t w := congrArg Subtype.val (congrArg Prod.fst he)
    have hv : plucker (g v * t v) = plucker (g w * t w) :=
      recover (hd v) (hd w) (congrArg Subtype.val (congrArg Prod.snd e)) (congrArg Prod.snd he)
    rw [he'] at hv
    have h := plucker_right (a := 1) (hv.trans (one_smul _ _).symm) (t w)⁻¹
    rw [mul_inv_cancel_right,mul_inv_cancel_right,one_smul,hg,hg] at h
    exact Subtype.ext h
  choose K hK hbound using (fun t : Sp n ℤ => comparison hH t ha')
  have hfin : Summable (fun x : ↥T × Bool => K x.1.val) := (hasSum_fintype _).summable
  have hs := hfin.mul_of_nonneg (denType_summable (n := n) B (σ := 2*a) (by linarith))
    (fun x => (hK _).le) (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (hs.comp_injective hinj).of_nonneg_of_le
    (fun v => Real.rpow_nonneg (height_nonneg hH _) _) (fun v => ?_)
  change _ ≤ K (t v) * ((denLattice (graph (g v * t v))).toAddSubgroup.index : ℝ)^(-(2*a))
  rw [graph_index (hd v),← hg v]
  exact hbound (t v) (g v) (hd v)

end RamifiedSiegelSeries.Spherical

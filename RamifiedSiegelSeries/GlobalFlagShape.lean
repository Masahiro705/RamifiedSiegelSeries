module

public import RamifiedSiegelSeries.GlobalFlagLattice

/-! # Unimodular shape of an integral Lagrangian plane in degree two -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix Complex
open scoped UpperHalfPlane

variable (g : Sp 2 ℝ) (δ : Sp 2 ℤ)

theorem off_diag : gram g δ 1 0 = gram g δ 0 1 := by
  simp [gram,Matrix.mul_apply,mul_comm]

theorem discriminant :
    volSq δ g = gram g δ 0 0 * gram g δ 1 1 - (gram g δ 0 1)^2 := by
  change (gram g δ).det = _
  rw [Matrix.det_fin_two,off_diag,sq]

theorem last_pos : 0 < gram g δ 1 1 := by
  have h : 0 ≤ gram g δ 1 1 := by
    simp only [gram,Matrix.mul_apply,Matrix.transpose_apply]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have he := volSq_pos g δ
  rw [discriminant] at he
  exact h.lt_of_ne (by intro e; rw [← e,mul_zero] at he; nlinarith)

def shape : ℍ :=
  ⟨⟨gram g δ 0 1 / gram g δ 1 1,Real.sqrt (volSq δ g) / gram g δ 1 1⟩,
    div_pos (Real.sqrt_pos.2 (volSq_pos g δ)) (last_pos g δ)⟩

theorem binary_length (v : Elliptic.Coord) :
    lengthSq g (embed δ v) =
      (v 0:ℝ)^2 * gram g δ 0 0 + 2*v 0*v 1 * gram g δ 0 1 +
        (v 1:ℝ)^2 * gram g δ 1 1 := by
  rw [gram_eval]
  simp only [dotProduct,mulVec,Fin.sum_univ_two,off_diag]
  ring

theorem height_shape (v : Elliptic.Coord) :
    Elliptic.height (shape g δ) v =
      lengthSq g (embed δ v) / Real.sqrt (volSq δ g) := by
  have hv : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
  have h := Elliptic.height_row (shape g δ) (v 0) (v 1)
  rw [hv] at h
  rw [h,binary_length]
  change ((v 1:ℝ) + (v 0:ℝ)*(gram g δ 0 1 / gram g δ 1 1))^2 /
    (Real.sqrt (volSq δ g) / gram g δ 1 1) + (v 0:ℝ)^2 *
     (Real.sqrt (volSq δ g) / gram g δ 1 1) = _
  have hd := last_pos g δ
  have hr := Real.sqrt_pos.mpr (volSq_pos g δ)
  field_simp
  rw [Real.sq_sqrt (volSq_pos g δ).le,discriminant]
  ring

def mass (g : Sp 2 ℝ) (m : ℝ) := ∑' u, lengthSq g u ^ (-m)

theorem mass_nonneg (m : ℝ) : 0 ≤ mass g m :=
  tsum_nonneg fun u => Real.rpow_nonneg (lengthSq_nonneg g u) _

/-- A single ambient Epstein sum controls all the varying shape sums. -/
theorem shape_majorant {m : ℝ} (hm : 2 < m) :
    (∑' v, 1 / Elliptic.height (shape g δ) v ^ m) ≤
      volSq δ g ^ (m/2) * mass g m := by
  have hs := summable_lengths g (m := m) (by simpa using hm)
  unfold mass
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum_of_inj (embed δ) (embed_injective δ)
    (fun u _ => mul_nonneg (Real.rpow_nonneg (volSq_pos g δ).le _)
      (Real.rpow_nonneg (lengthSq_nonneg g u) _)) ?_
    (Elliptic.summable_height _ (by linarith)) (hs.mul_left _)
  intro v
  rw [height_shape,Real.div_rpow (lengthSq_nonneg g _) (Real.sqrt_nonneg _),
    one_div,inv_div,div_eq_mul_inv,Real.rpow_neg (lengthSq_nonneg g _),
    Real.sqrt_eq_rpow,← Real.rpow_mul (volSq_pos g δ).le,show (1:ℝ)/2*m = m/2 by ring]

end RamifiedSiegelSeries.Spherical.Flag

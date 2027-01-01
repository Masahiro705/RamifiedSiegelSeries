module

public import RamifiedSiegelSeries.GlobalSharpCount
public import Mathlib.Analysis.PSeries

/-!
# A summable majorant for a bounded symmetric chart

Grouping by Smith type, the factor from counting matrices changes the exponent
from `-σ` to `n-σ`.  Summation over the individual Smith coefficients then
reduces the estimate to an ordinary real p-series.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Finset

/-- The part of a rational graph chart with entries in a fixed box. -/
abbrev Chart.Box (n B : ℕ) := {R : Matrix (Fin n) (Fin n) ℚ //
  R.IsSymm ∧ (∀ i j, |R i j| ≤ (B : ℚ)) ∧ (denLattice R).toAddSubgroup.index ≠ 0}

variable {n B : ℕ}

private theorem tuple_sum_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : Summable f)
    (T : Finset (Fin n → ℕ)) :
    ∑ d ∈ T, (∏ i, f (d i)) ≤ (∑' k, f k)^n := by
  let V := T.biUnion fun d => univ.image d
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin n => V) := by
    intro d hd
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_biUnion.mpr ⟨d,hd,mem_image_of_mem d (mem_univ i)⟩
  refine le_trans (b := (∑ k ∈ V, f k)^n) ?_
    (pow_le_pow_left₀ (sum_nonneg fun k _ => hf k) (hs.sum_le_tsum V fun k _ => hf k) n)
  rw [sum_pow']
  exact sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => prod_nonneg (fun i _ => hf _)

private theorem chart_fiber (S : Finset (Chart.Box n B)) (d : Fin n → ℕ) :
    #{R ∈ S | denType R.val = d} ≤ (2*B+1)^(n*n) * (∏ i, d i)^n := by
  let T := S.filter fun R => denType R.val = d
  have hi : Function.Injective (fun R : Chart.Box n B => R.val) := Subtype.val_injective
  change T.card ≤ _
  rw [← card_image_of_injective T hi]
  apply denType_count
  intro R hR
  obtain ⟨R,hT,rfl⟩ := mem_image.mp hR
  exact ⟨R.property.1,R.property.2.1,R.property.2.2,(mem_filter.mp hT).2⟩

/-- Sum a family grouped by n positive elementary divisors. Both graph
denominators and finite-index sublattices satisfy this fiber estimate. -/
theorem summable_by_smith_type {ι : Type} (t : ι → Fin n → ℕ) (A : ℕ)
    (hp : ∀ x, (∏ i, t x i) ≠ 0)
    (count : ∀ (S : Finset ι) (d : Fin n → ℕ), d ∈ S.image t →
      #{x ∈ S | t x = d} ≤ A * (∏ i, d i)^n)
    {σ : ℝ} (hσ : (n : ℝ) + 1 < σ) :
    Summable (fun x => ((∏ i, t x i : ℕ) : ℝ)^(-σ)) := by
  let f := fun k : ℕ => (k : ℝ)^((n : ℝ) - σ)
  have hf : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  let g := fun d : Fin n → ℕ => ((∏ i, d i : ℕ) : ℝ)^(-σ)
  refine summable_of_sum_le (c := (A : ℝ) * (∑' k, f k)^n)
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
  intro S
  have hmem : ∀ R ∈ S, t R ∈ S.image t := fun R hR => mem_image_of_mem t hR
  rw [← sum_fiberwise_of_maps_to' hmem g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tuple_sum_le f hf hs (S.image t))
    (Nat.cast_nonneg A))
  rw [Finset.mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hpos : 0 < ((∏ i, d i : ℕ) : ℝ) := by
    obtain ⟨R,_,rfl⟩ := mem_image.mp hd
    exact_mod_cast Nat.pos_of_ne_zero (hp R)
  rw [sum_const, nsmul_eq_mul]
  have hcnt : ((S.filter fun R => t R = d).card : ℝ) ≤ (A : ℝ) *
      ((∏ i, d i : ℕ) : ℝ)^n := by
    exact_mod_cast count S d hd
  refine le_trans (mul_le_mul_of_nonneg_right hcnt
    (show 0 ≤ g d from Real.rpow_nonneg hpos.le _)) ?_
  unfold f g
  rw [mul_assoc,Real.finsetProd_rpow _ (fun i => (d i : ℝ))
    (fun i _ => Nat.cast_nonneg _) _, ← Nat.cast_prod, sub_eq_add_neg,
    Real.rpow_add hpos, Real.rpow_natCast]

/-- Convergence over a single bounded graph chart at every exponent above the
critical one. The height here is the index, not its square. -/
theorem denType_summable (B : ℕ) {σ : ℝ} (hσ : (n : ℝ) + 1 < σ) :
    Summable (fun R : Chart.Box n B =>
      ((denLattice R.val).toAddSubgroup.index : ℝ)^(-σ)) := by
  have hp (R : Chart.Box n B) : (∏ i, denType R.val i) ≠ 0 := by
    rw [denType_prod _ R.property.2.2]
    exact R.property.2.2
  refine (summable_by_smith_type (fun R : Chart.Box n B => denType R.val)
    ((2*B+1)^(n*n)) hp (fun S d _ => chart_fiber S d) hσ).congr fun R => ?_
  rw [denType_prod _ R.property.2.2]

end RamifiedSiegelSeries.Spherical

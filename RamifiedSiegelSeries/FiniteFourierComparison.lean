module

public import RamifiedSiegelSeries.FiniteFourierWalk
public import RamifiedSiegelSeries.FourierExpansion

/-!
# Comparing the two finite matrices

The surjection sum divided by the number of surjections is the moment
weight at a = 0. The W-column multiplies it by the Gaussian binomial
transform. The frame recursion then gives CW = WH for both rectangular
and square W.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset AtInfinity
open scoped Classical

variable {m n i j k t r : ℕ}

theorem value_moment {Q : ℂ} (hQ : 1 < ‖Q‖) (hkj : k ≤ j) (hjn : j ≤ n) (i t : ℕ) :
    value Q (Q^n) k (j-k) =
      momentWeight Q n i 0 k t * ∏ b ∈ range j, (Q^n-Q^b) := by
  have hq : Q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hQ)
  have hd := factors_ne hQ (hkj.trans hjn)
  have he := prod_range_add (fun b => Q^n-Q^b) k (j-k)
  rw [Nat.add_sub_of_le hkj, ← factors_mul Q hq n k] at he
  rw [he, momentWeight, add_zero, show factors Q _ 0 = 1 by simp [factors]]
  unfold value
  rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hd, one_mul]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype K]
    {B : V →ₗ[K] V →ₗ[K] K} {X : Submodule K V}

theorem planes_nonempty (h : SplitOdd B m) (hi : i ≤ m) : (planes B i).Nonempty := by
  by_contra he
  have hc := planes_card h hi
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero] at hc
  have hn (r : ℕ) (hr : 0 < r) : (Fintype.card K : ℂ)^r - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (one_lt_pow₀ (Fintype.one_lt_card (α := K)) hr.ne').ne'
  exact (prod_ne_zero_iff.mpr fun a ha => div_ne_zero
    (hn _ (by have := mem_range.mp ha; omega)) (hn _ (by have := mem_range.mp ha; omega))) hc.symm

local notation "q" => (Fintype.card K : ℂ)

private theorem entry_sum (h : SplitOdd B m) (hx : X ∈ planes B i) (b : ℂ) (n j : ℕ) :
    entry q b m n i j =
      b * ∑ Y ∈ planes B j, value q (q^n) (pairingRank B X Y) (j-pairingRank B X Y) := by
  unfold entry
  have hs (k : ℕ) :
      pairSum q m i j (fun l _ => if l = k then 1 else 0) =
      ∑ Y ∈ planes B j, if pairingRank B X Y = k then (1 : ℂ) else 0 := by
    rw [← multiplicity_eq h hx, sum_boole]
    rfl
  simp_rw [hs, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun Y hY => ?_
  have hl := pairingRank_le B X Y
  rw [(mem_planes.mp hx).1,(mem_planes.mp hY).1] at hl
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hl))]

/-- Normalize the j-th column by the number of j-planes in the domain. -/
theorem entry_moment (h : SplitOdd B m) (hx : X ∈ planes B i) (hj : j ≤ n) (b : ℂ) :
    entry q b m n i j = b * (gaussian q n j * moment q m n i j 0) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hQ : 1 < ‖q‖ := by rw [Complex.norm_natCast]; exact hq
  have hp := gaussian_prod hq n j
  rw [Complex.ofReal_natCast] at hp
  have hm : moment q m n i j 0 =
      ∑ Z ∈ stratum B j j, pairWeight B X (columns K Z) (momentWeight q n i 0) := by
    rw [frameSum_eq h (mem_planes.mp hx).2, (mem_planes.mp hx).1]
    rfl
  rw [entry_sum h hx, hm, weighted_stratum B j j (fun Y => pairWeight B X Y (momentWeight q n i 0)),
    mul_left_comm (gaussian _ _ _), hp, sum_mul]
  congr 1
  refine sum_congr rfl fun Y hY => ?_
  have hl := pairingRank_le B X Y
  rw [(mem_planes.mp hY).1] at hl
  exact value_moment hQ (hl.trans (min_le_right _ _)) hj i _

private theorem CW_entry (h : SplitOdd B m) (i : Fin (min m n+1)) (r : Fin (n+1))
    (j : Fin (min m n+1)) (hx : X ∈ planes B i.val) :
    C (Fintype.card K) m n i j * W (Fintype.card K) m n j r =
      (((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ (2*m+1)) ^ (n+r.val)) *
        (gaussian q r.val j.val * moment q m n i.val j.val 0) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hj : j.val ≤ n := by omega
  have hg := gaussian_nonzero hq hj
  rw [Complex.ofReal_natCast] at hg
  have hb : (Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ (2*m+1) =
      (Real.sqrt (Fintype.card K) : ℂ)⁻¹ * (q^m)⁻¹ := by
    rw [pow_succ', pow_mul, inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (zero_lt_one.trans hq).le, inv_pow, Complex.ofReal_natCast]
  rw [C, Matrix.of_apply, W_gaussian, Complex.ofReal_natCast, entry_moment h hx hj, pow_add _ n r.val, hb]
  field_simp

private theorem CW_moment (h : SplitOdd B m) (i : Fin (min m n+1)) (r : Fin (n+1))
    (hx : X ∈ planes B i.val) :
    (C (Fintype.card K) m n * W (Fintype.card K) m n) i r =
      (((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ (2*m+1)) ^ (n+r.val)) *
        rowMoment q m n i.val r.val 0 := by
  rw [Matrix.mul_apply]
  simp_rw [fun j => CW_entry h i r j hx, ← mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => gaussian q r.val j * moment q m n i.val j 0)]
  simp only [rowMoment, pow_zero, div_one]
  rcases le_total (min m n) r.val with hl | hl
  · refine sum_subset (range_mono (Nat.succ_le_succ hl)) ?_
    intro j hj hn
    have hv : m < j := by
      rw [mem_range] at hj hn
      omega
    rw [moment_vanish h hx hv, mul_zero]
  · symm
    refine sum_subset (range_mono (Nat.succ_le_succ hl)) ?_
    intro j hj hn
    rw [gaussian, ite_eq_right (by rw [mem_range] at hn; omega), zero_mul]

/-- Theorem 14.1. The Fourier compression computed from the column-space
counts intertwines the row-space operator H, including when m < n. -/
theorem C_mul_W (h : SplitOdd B m) (n : ℕ) :
    C (Fintype.card K) m n * W (Fintype.card K) m n =
      W (Fintype.card K) m n * H (Fintype.card K) n := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  ext i r
  obtain ⟨X,hx⟩ := planes_nonempty h (show i.val ≤ m by omega)
  rw [CW_moment h i r hx, ← Complex.ofReal_natCast]
  exact FourierExpansion.expand hq i r (rowMoment (Fintype.card K : ℝ) m n i.val)
    (fun _ ha => rowMoment_zero hq (by omega) ha m)
    (fun _ _ ha => rowMoment_succ hq (Complex.ofReal_natCast _).symm h hx ha)

/-- Concretely, C is the matrix of the normalized negative Fourier sums
on the indicator functions of the zero-Gram rank strata. -/
theorem C_apply (h : SplitOdd B m) {ψ : AddChar K ℂ} (hψ : ψ ≠ 0)
    (i j : Fin (min m n+1)) (u : Fin n → V) (hu : u ∈ stratum B n i.val) :
    C (Fintype.card K) m n i j =
      (((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ (2*m+1)) ^ n) *
        ∑ v ∈ stratum B n j.val, ψ (-∑ l, B (u l) (v l)) := by
  rw [C, Matrix.of_apply, Complex.ofReal_natCast]
  exact (rank_compression h hψ _ hu j.val).symm

end RamifiedSiegelSeries.FiniteFourier

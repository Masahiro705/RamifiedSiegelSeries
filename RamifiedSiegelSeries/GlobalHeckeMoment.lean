module

public import RamifiedSiegelSeries.GlobalHeckeArray
public import RamifiedSiegelSeries.GlobalHeckePivot

/-! # Extraction of every stratum from the symmetric pivot sum -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Finset Local Matrix

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The spectral variable counts the rank of the pivot. -/
structure PivotFamily (χ : K → ℂ) (W : ℂ → (n : ℕ) → Sym n K → ℂ) : Prop where
  zero : χ 0 = 0
  mul : ∀ x y, χ (x*y) = χ x * χ y
  sq : ∀ x, x ≠ 0 → χ x ^ 2 = 1
  empty : ∀ Y T, W Y 0 T = 1
  inv : ∀ Y n (g : Matrix (Fin n) (Fin n) K), IsUnit g → ∀ T,
    W Y n (congruence g T) = W Y n T
  border : ∀ Y n x T, W Y (n+1) (Local.border x 0 T) =
    (if x = 0 then 1 else χ x * Y) * W Y n T

variable {χ : K → ℂ} {W : ℂ → (n : ℕ) → Sym n K → ℂ} {w : ℕ → ℕ → ℂ}

theorem PivotFamily.moment (h : PivotFamily χ W) (h2 : (2 : K) ≠ 0)
    (hw : ArrayLaw (Fintype.card K) (∑ x, χ x) (χ (-1)) w)
    {X : ℂ} (hx : X ≠ 0) (n : ℕ) :
    X^n * (∑ S, W X⁻¹ n S) = transform w n X := by
  have he : (∑ T, W X⁻¹ 0 T) = 1 := by
    let U : Sym 0 K := ⟨0, isSymm_zero⟩
    rw [sum_eq_single_of_mem U (mem_univ _),h.empty]
    exact fun T _ ht => False.elim (ht (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)))
  induction n using Nat.twoStepInduction with
  | zero => simp [he,transform,hw.zero]
  | one =>
    have hs (x : K) : (if x = 0 then 1 else χ x * X⁻¹) =
        (if x = 0 then 1 else 0) + χ x * X⁻¹ := by
      by_cases h' : x = 0 <;> simp [h',h.zero]
    rw [sum_border]
    simp only [Fintype.sum_unique,show (default : Fin 0 → K) = 0 from Subsingleton.elim _ _,
      h.border,← Finset.mul_sum,he,mul_one,hs,sum_add_distrib,← sum_mul,
      sum_ite_eq',mem_univ,ite_true,transform,sum_range_succ,sum_range_zero,hw.one.1,hw.one.2]
    field_simp
    ring
  | more n h₀ h₁ =>
    rw [hw.recursion, ← h₁, ← h₀, sum_pivot h2 χ h.zero h.mul h.sq X⁻¹ (W X⁻¹)
      (h.inv X⁻¹) (h.border X⁻¹) n,pow_succ X (n+1),pow_succ X n]
    field_simp

theorem PivotFamily.stratum (h : PivotFamily χ W) (h2 : (2 : K) ≠ 0)
    (hw : ArrayLaw (Fintype.card K) (∑ x, χ x) (χ (-1)) w)
    (A : (n : ℕ) → Sym n K → ℕ → ℂ)
    (ha : ∀ n S, ∃ j ≤ n, ∃ c : ℂ, (∀ i, A n S i = if j = i then c else 0) ∧
      ∀ Y, W Y n S = Y^(n-j) * c) {n i : ℕ} (hi : i ≤ n) :
    ∑ S, A n S i = w n i := by
  refine transform_inj (v := fun n i => ∑ S, A n S i) (fun X hx => ?_) hi
  rw [← h.moment h2 hw hx,transform]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  obtain ⟨j,hj,c,hc,hy⟩ := ha n S
  simp only [hc,hy,mul_ite,mul_zero,sum_ite_eq,mem_range,
    ite_eq_left (Nat.lt_succ_of_le hj),inv_pow,← mul_assoc,← pow_sub₀ _ hx
      (Nat.sub_le n j),Nat.sub_sub_self hj]

end RamifiedSiegelSeries.GlobalHecke

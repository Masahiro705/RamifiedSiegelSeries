module

public import RamifiedSiegelSeries.AtInfinityEntries

/-! # Gaussian binomials and ordered independent tuples -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.AtInfinity
open Finset

variable {q : ℝ} {r j : ℕ}

theorem gaussian_symm (q : ℂ) (hj : j ≤ r) : gaussian q r j = gaussian q r (r-j) := by
  rw [gaussian,gaussian,ite_eq_left hj,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self hj,
    mul_comm (fac q j)]

private theorem next_fac (q : ℂ) (i : ℕ) : fac q (i+1) = fac q i * (q^(i+1)-1) :=
  prod_range_succ _ _

theorem gaussian_diag (hq : 1 < q) (r : ℕ) : gaussian q r r = 1 := by
  have he : fac q 0 = 1 := by simp [fac]
  simp [gaussian,he,fac_ne hq]

theorem gaussian_base (hq : 1 < q) (r : ℕ) : gaussian q r 0 = 1 := by
  rw [gaussian_symm q (Nat.zero_le r), Nat.sub_zero, gaussian_diag hq]

theorem gaussian_pascal (hq : 1 < q) (hj : 0 < j) :
    (q:ℂ)^j * gaussian q r j + gaussian q r (j-1) = gaussian q (r+1) j := by
  by_cases h : j ≤ r
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have h1 : r+1-(d+1) = r-(d+1)+1 := by omega
    rw [Nat.succ_eq_add_one,gaussian,gaussian,gaussian,ite_eq_left h,ite_eq_left (by omega : d+1-1 ≤ r),
      ite_eq_left (by omega : d+1 ≤ r+1), h1, Nat.add_sub_cancel,
      show r-d = r-(d+1)+1 by omega]
    have hr := fac_ne hq (r-(d+1))
    have hr' := fac_ne hq (r-(d+1)+1)
    have hd := fac_ne hq d
    have hd' := fac_ne hq (d+1)
    field_simp
    rw [next_fac _ r,next_fac _ d,next_fac _ (r-(d+1))]
    have he : (q:ℂ)^(r+1) = (q:ℂ)^(d+1) * (q:ℂ)^(r-(d+1)+1) := by
      rw [← pow_add,show d+1+(r-(d+1)+1) = r+1 by omega]
    rw [he]
    ring
  by_cases h' : j = r+1
  · subst j
    rw [Nat.add_sub_cancel,gaussian_diag hq,gaussian_diag hq]
    simp [gaussian]
  simp [gaussian,h,show ¬ j-1 ≤ r by omega,show ¬ j ≤ r+1 by omega]

theorem frame_fac (q : ℂ) (hj : j ≤ r) :
    (∏ a ∈ range j, (q^r-q^a)) * fac q (r-j) = q^(∑ a ∈ range j, a) * fac q r := by
  induction j with
  | zero => simp
  | succ j ih =>
    specialize ih (by omega)
    rw [prod_range_succ,sum_range_succ,pow_add,
      show q^r-q^j = q^j * (q^(r-(j+1)+1)-1) by
        rw [mul_sub,← pow_add,show j+(r-(j+1)+1)=r by omega,mul_one]]
    rw [show r-j = r-(j+1)+1 by omega,next_fac] at ih
    linear_combination q^j * ih

theorem gaussian_prod (hq : 1 < q) (r j : ℕ) :
    gaussian q r j * (∏ a ∈ range j, ((q:ℂ)^j-(q:ℂ)^a)) =
      ∏ a ∈ range j, ((q:ℂ)^r-(q:ℂ)^a) := by
  by_cases h : j ≤ r
  · have hh := frame_fac (q:ℂ) (le_refl j)
    rw [Nat.sub_self, show fac q 0 = 1 by simp [fac], mul_one] at hh
    rw [gaussian,ite_eq_left h,hh]
    apply mul_right_cancel₀ (fac_ne hq (r-j))
    rw [frame_fac _ h]
    have hj := fac_ne hq j
    have hr := fac_ne hq (r-j)
    field_simp
  rw [gaussian,ite_eq_right h,zero_mul]
  exact (prod_eq_zero (mem_range.mpr (lt_of_not_ge h)) (by simp)).symm

end RamifiedSiegelSeries.AtInfinity

module

public import RamifiedSiegelSeries.AtInfinity

/-!
# The finite matrix H of (14.3)

Number columns of the local limit backwards, by r = n − j. Its
ungauged coefficient in row i factors into three q-factorials.
Two elementary shift identities verify the tridiagonal recurrence
including both boundaries. Thus cyclicity computes every entry without
classifying quadratic forms or assuming a Fourier comparison.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.AtInfinity
open Matrix Finset

variable {q : ℝ} {n i r : ℕ}

/-- Unnormalized q-factorial. -/
def fac (q : ℂ) (i : ℕ) : ℂ := ∏ k ∈ range i, (q^(k+1)-1)

/-- Gaussian binomial, zero outside the triangle. -/
def gaussian (q : ℂ) (i r : ℕ) : ℂ :=
  if r ≤ i then fac q i / (fac q r * fac q (i-r)) else 0

private theorem gap (hq : 1 < q) (i : ℕ) : (q:ℂ)^(i+1)-1 ≠ 0 := by
  rw [sub_ne_zero, ← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
  exact (one_lt_pow₀ hq (Nat.succ_ne_zero i)).ne'

theorem fac_ne (hq : 1 < q) (i : ℕ) : fac q i ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => gap hq k

private theorem fac2_ne (hq : 1 < q) (i : ℕ) : fac ((q:ℂ)^2) i ≠ 0 := by
  rw [← Complex.ofReal_pow]
  exact fac_ne (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)) i

private theorem fac_succ (q : ℂ) (i : ℕ) : fac q (i+1) = fac q i * (q^(i+1)-1) :=
  prod_range_succ _ _

private def tri (i : ℕ) : ℕ := ∑ k ∈ range i, k

private theorem tri_succ (i : ℕ) : tri (i+1) = tri i + i := sum_range_succ _ _

private def coeff (q : ℂ) (i r : ℕ) : ℂ :=
  if r ≤ i ∧ i%2 = r%2 then
    let a := (i-r)/2
    fac q i * (q^2)^(tri a) / (fac q r * fac (q^2) a * q^(tri i))
  else 0

private theorem coeff_down (hq : 1 < q) (i r : ℕ) :
    ((q:ℂ)^(i+1)-1) * coeff q i r =
      (q:ℂ)^i * ((q:ℂ)^(r+1)-1) * coeff q (i+1) (r+1) := by
  by_cases h : r ≤ i ∧ i%2 = r%2
  · have hq0 := Full.nz hq
    have hr := gap hq r
    have hf := fac_ne hq r
    have hf' := fac2_ne hq ((i-r)/2)
    simp only [coeff,ite_eq_left h,ite_eq_left (by omega : r+1 ≤ i+1 ∧ (i+1)%2 = (r+1)%2),
      Nat.add_sub_add_right,fac_succ,tri_succ,pow_add _ (tri i)]
    field_simp
  · simp only [coeff,ite_eq_right h,ite_eq_right (by omega :
      ¬ (r+1 ≤ i+1 ∧ (i+1)%2 = (r+1)%2)),mul_zero]

private theorem coeff_up (hq : 1 < q) (i r : ℕ) :
    ((q:ℂ)^(i+1)-1) * (((q:ℂ)^(r+1)-1) * coeff q i (r+1)) =
      (q:ℂ) * ((q:ℂ)^(i+1)-(q:ℂ)^r) * coeff q (i+1) r := by
  by_cases h : r+1 ≤ i ∧ i%2 = (r+1)%2
  · let a := (i-(r+1))/2
    have he : i+1 = r + 2*(a+1) := by unfold a; omega
    have hp : (q:ℂ)^(i+1)-(q:ℂ)^r = (q:ℂ)^r * (((q:ℂ)^2)^(a+1)-1) := by
      rw [he,pow_add,pow_mul,mul_sub,mul_one]
    have hq0 := Full.nz hq
    have hr := gap hq r
    have hf := fac_ne hq r
    have hf' := fac2_ne hq a
    have hne : ((q:ℂ)^2)^(a+1)-1 ≠ 0 := by
      rw [← Complex.ofReal_pow]
      exact gap (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)) a
    have ht : (q:ℂ)^i = (q:ℂ)^r * ((q:ℂ)^2)^a * q := by
      rw [← pow_mul,← pow_add,← pow_succ,show r+2*a+1=i by omega]
    rw [hp]
    simp only [coeff,ite_eq_left h,ite_eq_left (by omega : r ≤ i+1 ∧ (i+1)%2 = r%2),
      show (i+1-r)/2 = a+1 by omega,show (i-(r+1))/2 = a from rfl,
      fac_succ,tri_succ,pow_add _ (tri i),pow_add _ (tri a),ht]
    field_simp
  · by_cases he : r = i+1
    · rw [show coeff (q:ℂ) i (r+1) = 0 from ite_eq_right h,he,sub_self]
      simp
    · simp only [coeff,ite_eq_right h,ite_eq_right (by omega :
        ¬ (r ≤ i+1 ∧ (i+1)%2 = r%2)),mul_zero]

private theorem coeff_prev (hq : 1 < q) (i r : ℕ) :
    ((q:ℂ)^i-1) * coeff q (i-1) r =
      (q:ℂ)^i/q * (((q:ℂ)^(r+1)-1) * coeff q i (r+1)) := by
  cases i with
  | zero => simp [coeff]
  | succ i =>
    rw [Nat.add_sub_cancel, coeff_down hq i r, pow_succ (q:ℂ) i,
      mul_div_cancel_right₀ _ (Full.nz hq),mul_assoc]

private theorem coeff_rec (hq : 1 < q) (i r n : ℕ) :
    ((q:ℂ)^i-1) * coeff q (i-1) r + ((q:ℂ)^n-(q:ℂ)^i) * coeff q (i+1) r =
      ((q:ℂ)^n*q/(q:ℂ)^r-1) * (if r = 0 then 0 else coeff q i (r-1)) +
      (q:ℂ)^n/(q:ℂ)^(r+1) * (((q:ℂ)^(r+1)-1) * coeff q i (r+1)) := by
  have hd : ((q:ℂ)^(i+1)-1) * (if r = 0 then 0 else coeff q i (r-1)) =
      (q:ℂ)^i * ((q:ℂ)^r-1) * coeff q (i+1) r := by
    cases r with
    | zero => simp
    | succ r => simpa using coeff_down hq i r
  have h0 := Full.nz hq
  rw [coeff_prev hq]
  apply mul_left_cancel₀ (gap hq i)
  rw [mul_add, mul_add,mul_left_comm _ (_ / _),
    mul_left_comm _ (_ * _ / _ - 1),mul_left_comm _ ((q:ℂ)^n/(q:ℂ)^(r+1)),
    hd,coeff_up hq,pow_succ,pow_succ]
  field_simp
  ring

private theorem cT_single (q : ℝ) (j : Fin (n+1)) :
    cT q n (Pi.single j 1) =
      (if hj : j.val < n then ((q:ℂ)^(j.val+1)-1) •
        (Pi.single (⟨j.val+1, by omega⟩ : Fin (n+1)) 1 : CVec n) else 0) +
      (if hj : 0 < j.val then ((q:ℂ)^n-(q:ℂ)^(j.val-1)) •
        (Pi.single (⟨j.val-1, by omega⟩ : Fin (n+1)) 1 : CVec n) else 0) := by
  funext k
  rw [cT_apply, Pi.add_apply]
  congr 1
  · split
    · simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply,Fin.ext_iff]
      by_cases he : k.val = j.val + 1
      · simp [he]
      rw [ite_eq_right he, mul_zero]
      by_cases hk : k.val = 0
      · simp [hk]
      rw [ite_eq_right (show k.val - 1 ≠ j.val by omega),mul_zero]
    · simp only [Pi.zero_apply,Pi.single_apply,Fin.ext_iff]
      by_cases hk : k.val = 0
      · simp [hk]
      rw [ite_eq_right (show k.val - 1 ≠ j.val by omega),mul_zero]
  · split
    · simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply,Fin.ext_iff]
      by_cases he : k.val = j.val - 1
      · rw [he, ite_eq_left rfl,ite_eq_left (show min (j.val-1+1) n = j.val by omega)]
      rw [ite_eq_right he,mul_zero]
      by_cases hk : k.val = n
      · rw [hk,sub_self, zero_mul]
      rw [ite_eq_right (show min (k.val+1) n ≠ j.val by omega),mul_zero]
    · simp only [Pi.zero_apply, Pi.single_apply,Fin.ext_iff]
      by_cases hk : k.val = n
      · rw [hk,sub_self, zero_mul]
      rw [ite_eq_right (show min (k.val+1) n ≠ j.val by omega),mul_zero]

private theorem row_step (hq : 1 < q) (f : CRow n) (hi : i < n)
    (hf : ∀ j : Fin (n+1), f (Pi.single j 1) = coeff q i (n-j.val))
    (j : Fin (n+1)) :
    f (cT q n (Pi.single j 1)) =
      ((q:ℂ)^i-1) * coeff q (i-1) (n-j.val) +
        ((q:ℂ)^n-(q:ℂ)^i) * coeff q (i+1) (n-j.val) := by
  have h0 := Full.nz hq
  rw [coeff_rec hq,cT_single,map_add]
  congr 1
  · split
    · rw [map_smul, hf, smul_eq_mul, ite_eq_right (show n-j.val ≠ 0 by omega),
        show (q:ℂ)^n*q/(q:ℂ)^(n-j.val) = (q:ℂ)^(j.val+1) by
          rw [div_eq_iff (pow_ne_zero _ h0),← pow_add,← pow_succ,
            show j.val+1+(n-j.val)=n+1 by omega]]
      rw [show n-j.val-1 = n-(j.val+1) by omega]
    · rw [map_zero,ite_eq_left (show n-j.val = 0 by omega),mul_zero]
  · split
    · rw [map_smul,hf,smul_eq_mul,← mul_assoc,
        show (q:ℂ)^n/(q:ℂ)^(n-j.val+1)*((q:ℂ)^(n-j.val+1)-1) =
          (q:ℂ)^n-(q:ℂ)^(j.val-1) by
            rw [mul_sub,div_mul_cancel₀ _ (pow_ne_zero _ h0),mul_one,
              div_eq_iff (pow_ne_zero _ h0) |>.mpr
                (show (q:ℂ)^n = (q:ℂ)^(j.val-1)*(q:ℂ)^(n-j.val+1) by
                  rw [← pow_add,show j.val-1+(n-j.val+1)=n by omega])]]
      rw [show n-j.val+1 = n-(j.val-1) by omega]
    · rw [map_zero,show coeff (q:ℂ) i (n-j.val+1) = 0 from
        ite_eq_right (by omega),mul_zero,mul_zero]

private theorem endpoint_coeff (hq : 1 < q) (n i : ℕ) (hi : i ≤ n) (j : Fin (n+1)) :
    walkPoly q n i (Pi.single j 1) (Fin.last n) = coeff q i (n-j.val) := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    cases i with
    | zero =>
      by_cases he : j.val = n
      · rw [show j = Fin.last n from Fin.ext he]
        simp [coeff,fac,tri]
      · simp [Fin.ext_iff,Ne.symm he,coeff,show ¬n-j.val ≤ 0 by omega]
    | succ i =>
      have hq' : (q:ℂ)^n-(q:ℂ)^i ≠ 0 := by
        rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
        exact (sub_pos.mpr (pow_lt_pow_right₀ hq hi)).ne'
      have h := row_step hq ((LinearMap.proj (Fin.last n) : CRow n).comp
        (walkPoly q n i)) hi (ih i (by omega) (by omega)) j
      simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h
      rw [walkPoly_succ]
      simp only [LinearMap.smul_apply,LinearMap.sub_apply,mul_apply_eq_comp,Pi.smul_apply,
        Pi.sub_apply,smul_eq_mul,h,ih (i-1) (by omega) (by omega),add_sub_cancel_left,
        inv_mul_cancel_left₀ hq']

private theorem fac_even (q : ℂ) (a : ℕ) :
    fac q (2*a) = fac (q^2) a * ∏ k ∈ range a, (q^(2*k+1)-1) := by
  induction a with
  | zero => simp [fac]
  | succ a ih =>
    rw [Nat.mul_succ,fac_succ q (2*a+1),fac_succ q (2*a),ih,
      fac_succ (q^2),prod_range_succ,← pow_mul,Nat.mul_succ]
    ring

/-- All forbidden entries of H vanish, including the anti-triangular region. -/
theorem H_zero (hq : 1 < q) (i j : Fin (n+1))
    (h : ¬ ∃ a : ℕ, j.val = n-i.val+2*a) : H q n j i = 0 := by
  have h' : ¬ (n-j.val ≤ i.val ∧ i.val%2 = (n-j.val)%2) := by
    intro ht
    exact h ⟨(i.val-(n-j.val))/2,by omega⟩
  simp only [H,M,transpose_apply,of_apply,endpoint,endpoint_coeff hq n i.val (by omega),
    coeff,ite_eq_right h',mul_zero]

/-- Formula (14.3), with the triangular exponent in the denominator. -/
theorem H_entry (hq : 1 < q) (i j : Fin (n+1)) {a : ℕ} (h : j.val = n-i.val+2*a) :
    H q n j i = (q:ℂ)^(a^2) / (q:ℂ)^(i.val*(i.val+1)/2) *
      gaussian q i.val (2*a) * ∏ k ∈ range a, ((q:ℂ)^(2*k+1)-1) := by
  have hi : n-j.val ≤ i.val ∧ i.val%2 = (n-j.val)%2 := by omega
  have he : i.val*(i.val+1)/2 = tri i.val + i.val := by
    rw [← tri_succ,tri,sum_range_id,Nat.add_sub_cancel, Nat.mul_comm (i.val+1)]
  have ha : a^2 = 2*tri a+a := by
    rw [Nat.mul_comm 2,tri,sum_range_id_mul_two,sq]
    cases a <;> simp [Nat.mul_succ]
  have hq0 := Full.nz hq
  have hf := fac_ne hq (i.val-2*a)
  have hf' := fac2_ne hq a
  have hg := fac_ne hq (2*a)
  rw [fac_even] at hg
  have ho := right_ne_zero_of_mul hg
  simp only [H,M,transpose_apply,of_apply,endpoint,endpoint_coeff hq n i.val (by omega),
    coeff,ite_eq_left hi,show (i.val-(n-j.val))/2 = a by omega,gaussian,
    ite_eq_left (show 2*a ≤ i.val by omega),fac_even,he,ha,
    show n+i.val-j.val = 2*(i.val-a) by omega]
  rw [show n-j.val = i.val-2*a by omega,inv_pow,pow_mul,← Complex.ofReal_pow, Real.sq_sqrt (zero_lt_one.trans hq).le,
    pow_sub₀ _ hq0 (show a ≤ i.val by omega),pow_add, pow_add, pow_mul]
  field_simp

end RamifiedSiegelSeries.AtInfinity

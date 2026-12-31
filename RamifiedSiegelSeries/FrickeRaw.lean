module

public import RamifiedSiegelSeries.Fricke

/-! # The same first-to-last row relation for the terminating series -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {q : ℝ} {ε z β : ℂ} {n : ℕ}

private theorem powers_sum {j k : ℕ} (hk : n = j+2*k) :
    (n-1)*n+n+(n+1)*k = (n-1)*(n+2*k)/2+n*(n+1)/2+2*k := by
  have h₁ := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h₂ := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  have h₃ : (n-1)*(n+2*k) = n*(n-1)+2*((n-1)*k) := by ring
  have h₄ : (n-1)*n = n*(n-1) := Nat.mul_comm _ _
  by_cases hn : n = 0
  · have hk' : k = 0 := by omega
    rw [hn,hk']
  have h₅ : (n+1)*k = (n-1)*k+2*k := by
    rw [show n+1 = n-1+2 by omega, Nat.add_mul]
  have h₆ : n*(n+1) = n*(n-1)+2*n := by
    rw [show n+1 = n-1+2 by omega, Nat.mul_add, Nat.mul_comm n 2]
  omega

private theorem powers_eq (hq : (q:ℂ) ≠ 0) (hz : z ≠ 0)
    (hε : ε^2 = 1) {j k : ℕ} (hk : n = j+2*k) :
    (ε / (q:ℂ))^(2*k) * (q:ℂ)^((n-1)*n) =
      (((z^2)⁻¹)^k * (q:ℂ)^((n-1)*(n+2*k)/2) * (ε/(q:ℂ))^n) *
      (ε^j * (q:ℂ)^(n*(n+1)/2) * z^(2*k) / (q:ℂ)^((n+1)*k)) := by
  have h₁ : ε^(2*k) = 1 := by rw [pow_mul,hε,one_pow]
  have h₂ : ε^n * ε^j = 1 := by
    rw [← pow_add, show n+j = 2*(j+k) by omega, pow_mul, hε, one_pow]
  have he := congrArg (fun r : ℕ => (q:ℂ)^r) (powers_sum hk)
  simp only [pow_add] at he
  rw [div_pow,div_pow,h₁, inv_pow, ← pow_mul]
  field_simp
  linear_combination he - ((q:ℂ)^((n-1)*(n+2*k)/2) * (q:ℂ)^(n*(n+1)/2) * (q:ℂ)^(2*k)) * h₂

theorem rawMatrix_fricke (hq : 1 < q) (hz : z ≠ 0)
    (hr : Full.Regular q ((z^2)⁻¹*q/(q:ℂ)^n) n)
    (hβ : β ^ 2 = ε / (q : ℂ)) (hε : ε^2 = 1) (j : Fin (n+1)) :
    rawMatrix q ((z^2)⁻¹) β n 0 j =
      ε^j.val * (q:ℂ)^(n*(n+1)/2) * z^(n-j.val) / (q:ℂ)^((n+1)*(n-j.val)/2) *
        rawMatrix q ((z^2)⁻¹) β n (Fin.last n) j.rev := by
  have hu := inv_ne_zero (pow_ne_zero 2 hz)
  have hj : j.rev.val = n-j.val := by rw [Fin.val_rev]; omega
  rw [rawMatrix_eq hq hu hr]
  by_cases hp : (n-j.val)%2 = 0
  · obtain ⟨k,hk⟩ : ∃ k, n = j.val + 2*k := ⟨(n-j.val)/2,by omega⟩
    have hq' := Full.nz hq
    have hε' : ε ≠ 0 := by intro h; simp [h] at hε
    have he := fullM_reflect hq hu hr β (Fin.last n) j.rev (by simp)
    rw [Fin.val_last, hj, Fin.rev_last, Fin.rev_rev, show n-j.val = 2*k by omega,
      show (n+2*k-n)/2 = k by omega, pow_mul β 2, pow_mul β 2, hβ,
      mul_right_comm ((ε/(q:ℂ))^(2*k)), ← mul_assoc (_ * _) ((ε/(q:ℂ))^n),
      powers_eq hq' hz hε hk, mul_assoc (_ * _ * _)] at he
    rw [show n-j.val = 2*k by omega, show (n+1)*(2*k)/2 = (n+1)*k by
      rw [show (n+1)*(2*k) = (n+1)*k*2 by ring, Nat.mul_div_cancel _ (by decide : 0<2)]]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero k hu) (pow_ne_zero _ hq'))
      (pow_ne_zero n (div_ne_zero hε' hq'))) he.symm
  · rw [fullM_support _ _ _ _ _ _ (by simp; omega),
      fullM_support _ _ _ _ (Fin.last n) j.rev (by rw [Fin.val_last,hj]; omega),mul_zero]

end RamifiedSiegelSeries.Local

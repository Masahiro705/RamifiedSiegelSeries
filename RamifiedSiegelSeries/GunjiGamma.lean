module

public import RamifiedSiegelSeries.GunjiRise
public import RamifiedSiegelSeries.GunjiUpReflection

/-!
# Gunji's completion factors and raising coefficients

The adjacent quotient of the completion factors telescopes separately
in even and odd degree. On reflection, the two quotients combine to
give the raising coefficient in the triangular eigenbasis.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Finset

variable {q X Y χ β : ℂ} {n i : ℕ}

private def numerator (q X : ℂ) (r : ℕ) :=
  ∏ k ∈ range r, (X^2-q^(2*(k+1)))

private def denominator (q X : ℂ) (i r : ℕ) :=
  ∏ k ∈ range r, (X^2-q^(2*i+1-2*(k+1)))

private theorem gamma_eq (q X β : ℂ) (i : ℕ) :
    gamma q X β i = β^i * (numerator q X (i/2) / denominator q X i (i/2)) := by
  simp only [gamma,numerator,denominator,prod_div_distrib]

private theorem denominator_step (q X : ℂ) (i r : ℕ) :
    denominator q X (i+1) (r+1) = denominator q X i r * (X^2-q^(2*i+1)) := by
  unfold denominator
  rw [prod_range_succ']
  simp only [show 2*(i+1)+1-2*(0+1) = 2*i+1 by omega,
    show ∀ k, 2*(i+1)+1-2*(k+1+1) = 2*i+1-2*(k+1) by intro;omega]

private theorem denominator_even (q X : ℂ) {i r : ℕ} (he : i=2*r) :
    denominator q X (i+1) r * (X^2-q^(i+1)) = denominator q X i r * (X^2-q^(2*i+1)) := by
  rw [← denominator_step]
  unfold denominator
  rw [prod_range_succ,show 2*(i+1)+1-2*(r+1)=i+1 by omega]

theorem gamma_succ (β : ℂ) (h : ∀ k : ℕ, k ≤ 2*i+1 → X^2 ≠ q^k) :
    gamma q X β (i+1) = β * ((X^2-q^(i+1))/(X^2-q^(2*i+1))) * gamma q X β i := by
  rw [gamma_eq,gamma_eq,pow_succ]
  have h₀ := sub_ne_zero.mpr (h (i+1) (by omega))
  by_cases he : i%2=0
  · rw [show (i+1)/2=i/2 by omega]
    have hD := denominator_even q X (show i=2*(i/2) by omega)
    have eq : (X^2-q^(i+1))/(X^2-q^(2*i+1)) *
        (numerator q X (i/2) / denominator q X i (i/2)) =
          numerator q X (i/2) / denominator q X (i+1) (i/2) := by
      rw [div_mul_div_comm,mul_comm (X^2-q^(2*i+1)),← hD,
        mul_comm (X^2-q^(i+1)), mul_div_mul_right _ _ h₀]
    rw [← eq]
    ac_rfl
  rw [show (i+1)/2=i/2+1 by omega,denominator_step]
  unfold numerator
  rw [prod_range_succ,show 2*(i/2+1)=i+1 by omega]
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

private theorem b_two (hp : q ≠ 0) (X χ : ℂ) (i : ℕ) :
    b q X χ i (i+2) =
      -χ*q*((q^(i+1)-1)*(q^(i+2)-1)) / ((X^2-q^(2*i+3))*(q^2-1)) := by
  rw [b_product X χ hp (show i+2*1=i+2 by omega),prod_two]
  simp [denom]

private theorem prev_two (hp : q ≠ 0) (X χ β : ℂ) (n i : ℕ) :
    (q^n-q^(i-1))/β * (if 0 < i then b q X χ (i-1) (i+1) else 0) =
      (q^n-q^i/q)/β *
        (-χ*q*((q^i-1)*(q^(i+1)-1)) / ((X^2-q^(2*i+1))*(q^2-1))) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [ite_eq_left (Nat.succ_pos i),Nat.add_sub_cancel,b_two hp X χ,
      show 2*(i+1)+1 = 2*i+3 by omega,pow_succ q i,mul_div_cancel_right₀ _ hp]

private theorem rise_alg {q z β : ℂ} (t N : ℂ) (hq : q ≠ 0) (hb : β ≠ 0)
    (hq' : q^2-1 ≠ 0) (hz₁ : z-q*t^2 ≠ 0) (hz₂ : z-q^3*t^2 ≠ 0) :
    (q*t-1)*β +
      (-(β^2*q)*q*((q*t-1)*(q^2*t-1))/((z-q^3*t^2)*(q^2-1)))*(N-q*t)/β -
      (N-t/q)/β * (-(β^2*q)*q*((t-1)*(q*t-1))/((z-q*t^2)*(q^2-1))) =
        β*(q*t-1)*((z-q*t)/(z-q*t^2))*((z-q^2*N*t)/(z-q^3*t^2)) := by
  field_simp
  ring

theorem rise_factor (hp : Good q) (hb : β ≠ 0) (hβ : β^2=χ/q)
    (h : ∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ q^k) (hi : i<n) :
    rise q X χ β n i =
      β*(q^(i+1)-1)*((X^2-q^(i+1))/(X^2-q^(2*i+1)))*
        ((X^2-q^2*q^n*q^i)/(X^2-q^(2*i+3))) := by
  have he : q^(2*i+1) = q*(q^i)^2 := by rw [pow_succ',Nat.mul_comm 2,pow_mul]
  have he' : q^(2*i+3) = q^3*(q^i)^2 := by rw [pow_add,Nat.mul_comm 2,pow_mul,mul_comm]
  have h₁ := sub_ne_zero.mpr (h (2*i+1) (by omega))
  have h₂ := sub_ne_zero.mpr (h (2*i+3) (by omega))
  rw [he] at h₁
  rw [he'] at h₂
  rw [rise,prev_two hp.1,b_two hp.1,← (eq_div_iff hp.1).mp hβ,he,he',
    pow_succ' q i,show q^(i+2)=q^2*q^i by rw [pow_add,mul_comm]]
  exact rise_alg (q^i) (q^n) hp.1 hb (sub_ne_zero.mpr (hp.2 _ (by decide))) h₁ h₂

private theorem gamma_reflected_gap (hp : q ≠ 0) (hx : X ≠ 0) (hy : Y=q^(n+1)/X)
    (h : ∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ q^k) : ∀ k : ℕ, k ≤ 2*n+2 → Y^2 ≠ q^k := by
  intro k hk he
  rw [hy,div_pow] at he
  apply h (2*n+2-k) (by omega)
  apply mul_left_cancel₀ (pow_ne_zero k hp)
  rw [← (div_eq_iff (pow_ne_zero _ hx)).mp he,← pow_mul,← pow_add]
  congr 1; omega

private theorem ratio_alg {z y q a t N : ℂ} (hz : z ≠ 0)
    (he : N=a*t*q) (hy : y=(q*N)^2/z)
    (hg : z-q^3*t^2 ≠ 0) (hf : y-q*a^2 ≠ 0) :
    (N-a)*((y-a*q)/(y-q*a^2)) = (q*t-1)*((z-q^2*N*t)/(z-q^3*t^2)) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_div_iff hf hg]
  rw [hy,he]
  field_simp
  ring

theorem reflected_ratio (hp : q ≠ 0) (hx : X ≠ 0) (hy : Y=q^(n+1)/X)
    (h : ∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ q^k) (hi : i<n) :
    (q^n-q^(n-i-1))*((Y^2-q^(n-i-1+1))/(Y^2-q^(2*(n-i-1)+1))) =
    (q^(i+1)-1)*((X^2-q^2*q^n*q^i)/(X^2-q^(2*i+3))) := by
  have he (k : ℕ) : q^(2*k+1) = q*(q^k)^2 := by rw [pow_succ',Nat.mul_comm 2,pow_mul]
  have he' : q^(2*i+3) = q^3*(q^i)^2 := by rw [pow_add,Nat.mul_comm 2,pow_mul,mul_comm]
  have hg := sub_ne_zero.mpr (h (2*i+3) (by omega))
  have hf := sub_ne_zero.mpr (gamma_reflected_gap hp hx hy h (2*(n-i-1)+1) (by omega))
  rw [he] at hf
  rw [he'] at hg
  rw [he',he,pow_succ q (n-i-1),pow_succ' q i]
  refine ratio_alg (pow_ne_zero _ hx) ?_ ?_ hg hf
  · rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [hy,div_pow,pow_succ' q n]

private theorem gamma_alg {r a b t l v w : ℂ}
    (hb : β ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0) (he : l*b = r*t) :
    β*r*a*t * (v / (β*a*w)) = l/β * (β*b*v/w) := by
  field_simp
  rw [← he]
  ring

theorem rise_gamma (hp : Good q) (hx : X ≠ 0) (hy : Y=q^(n+1)/X)
    (hb : β ≠ 0) (hβ : β^2=χ/q)
    (h : ∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ q^k) (hi : i<n) :
    rise q X χ β n i * (gamma q Y β (n-i-1) / gamma q X β (i+1)) =
      (q^n-q^(n-i-1))/β * (gamma q Y β (n-i) / gamma q X β i) := by
  have hu : Regular q X n := fun k _ hk => h k (by omega)
  have hw := hu.gamma_ne hb ⟨i,by omega⟩
  have hv : gamma q Y β (n-i) =
      β * ((Y^2-q^(n-i-1+1))/(Y^2-q^(2*(n-i-1)+1))) * gamma q Y β (n-i-1) := by
    nth_rw 1 [show n-i=n-i-1+1 by omega]
    exact gamma_succ β (fun k hk => gamma_reflected_gap hp.1 hx hy h k (by omega))
  rw [rise_factor hp hb hβ h hi, gamma_succ β (i := i) (fun k hk => h k (by omega)),hv]
  exact gamma_alg hb (div_ne_zero (sub_ne_zero.mpr (h _ (by omega)))
    (sub_ne_zero.mpr (h _ (by omega)))) hw (reflected_ratio hp.1 hx hy h hi)


/-- The adjacent quotient of the quadratic completion, including i = 0. -/
theorem gamma_ratio (hb : β ≠ 0) (h : ∀ k : ℕ, k ≤ 2*i+1 → X^2 ≠ q^k) :
    gamma q X β (i+1) / gamma q X β i =
      β * ((X^2-q^(i+1))/(X^2-q^(2*i+1))) := by
  have hr : Regular q X i := fun k _ hk => h k (by omega)
  have he : gamma q X β i ≠ 0 := hr.gamma_ne hb (Fin.last i)
  rw [gamma_succ β h,mul_div_cancel_right₀ _ he]

end RamifiedSiegelSeries.Gunji

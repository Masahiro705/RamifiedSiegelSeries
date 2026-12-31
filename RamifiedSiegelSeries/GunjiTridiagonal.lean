module

public import Mathlib.Tactic.LinearCombination

public import RamifiedSiegelSeries.GunjiBands

/-! # The two adjacent diagonals in the q-Krawtchouk basis -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {n : ℕ} {q : ℝ} {X χ β u : ℂ}

variable {i j : Fin (n+1)}

private theorem factor_up (hq : 1 < q) (hb : β ≠ 0) (h : i ≠ j) :
    ((q:ℂ)*θ q n i - ((q:ℂ)^(n-j.val)-(q:ℂ)^2*(q:ℂ)^j.val)) *
      (back q β i j - (q:ℂ)^(n-j.val)*coord q β i j) = 0 := by
  have h1 := coord_rel hq hb i j
  have h2 := back_rel hq hb i j
  rw [ite_eq_right h,mul_zero,sub_zero] at h2
  have he : (q:ℂ)^n = (q:ℂ)^(n-j.val)*(q:ℂ)^j.val := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he] at h2
  unfold θ at *
  linear_combination h2 - (q:ℂ)^(n-j.val) * h1

private theorem factor_down (hq : 1 < q) (hb : β ≠ 0) (h : i ≠ j) :
    ((q:ℂ)*θ q n i - ((q:ℂ)^2*(q:ℂ)^(n-j.val)-(q:ℂ)^j.val)) *
      (back q β i j + (q:ℂ)^j.val*coord q β i j) = 0 := by
  have h1 := coord_rel hq hb i j
  have h2 := back_rel hq hb i j
  rw [ite_eq_right h,mul_zero,sub_zero] at h2
  have he : (q:ℂ)^n = (q:ℂ)^(n-j.val)*(q:ℂ)^j.val := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he] at h2
  unfold θ at *
  linear_combination h2 + (q:ℂ)^j.val * h1

private theorem step_index (hq : 1 < q)
    (he : (q:ℂ)*θ q n i = (q:ℂ)^(n-j.val)-(q:ℂ)^2*(q:ℂ)^j.val) :
    i.val = j.val+1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hne : (q:ℂ)^(n-i.val) + q*(q:ℂ)^j.val ≠ 0 := by
    exact_mod_cast (show q^(n-i.val)+q*q^j.val ≠ 0 by positivity)
  have hpow : (q:ℂ)^(n-i.val)*(q:ℂ)^i.val =
      (q:ℂ)^(n-j.val)*(q:ℂ)^j.val := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  have h : (q:ℂ)^i.val = (q:ℂ)^(j.val+1) := by
    apply mul_left_cancel₀ hne
    rw [pow_succ]
    unfold θ at he
    linear_combination hpow - (q:ℂ)^j.val * he
  exact (pow_right_strictMono₀ hq).injective (by exact_mod_cast h)

private theorem step_index' (hq : 1 < q)
    (he : (q:ℂ)*θ q n i = (q:ℂ)^2*(q:ℂ)^(n-j.val)-(q:ℂ)^j.val) :
    j.val = i.val+1 := by
  let k : Fin (n+1) := ⟨n-i.val,by omega⟩
  let l : Fin (n+1) := ⟨n-j.val,by omega⟩
  have h : k.val = l.val+1 := by
    apply step_index hq
    simp only [θ,k,l,Nat.sub_sub_self (show i.val ≤ n by omega),Nat.sub_sub_self (show j.val ≤ n by omega)]
    unfold θ at he
    linear_combination -he
  unfold k l at h
  simp only at h
  omega

theorem coord_outside (hq : 1 < q) (hb : β ≠ 0) (hne : i ≠ j)
    (ha : i.val ≠ j.val+1) (hd : j.val ≠ i.val+1) :
    coord q β i j = 0 ∧ back q β i j = 0 := by
  have h1 := (mul_eq_zero.mp (factor_up hq hb hne)).resolve_left
    (fun h ↦ ha (step_index hq (sub_eq_zero.mp h)))
  have h2 := (mul_eq_zero.mp (factor_down hq hb hne)).resolve_left
    (fun h ↦ hd (step_index' hq (sub_eq_zero.mp h)))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn : (q:ℂ)^(n-j.val)+(q:ℂ)^j.val ≠ 0 := by
    exact_mod_cast (show q^(n-j.val)+q^j.val ≠ 0 by positivity)
  have hc : coord q β i j = 0 := by
    apply (mul_eq_zero.mp (show ((q:ℂ)^(n-j.val)+(q:ℂ)^j.val)*coord q β i j = 0 by
      linear_combination h2 - h1)).resolve_left hn
  exact ⟨hc,by simpa [hc] using h1⟩

def spectralD (q : ℝ) (X χ β : ℂ) (n : ℕ) : Square n :=
  (fullK q β n)⁻¹ * (D q X χ n)ᵀ * fullK q β n

theorem spectralD_entry (hq : 1 < q) (hb : β ≠ 0)
    (hβ : β^2 = χ / q) (hX : X^2 = (q:ℂ)^(n+1)*u) (i j : Fin (n+1)) :
    spectralD q X χ β n i j = (q:ℂ) * (
      ((q:ℂ)^(n+1)+1) * (if i = j then 1 else 0) +
      (q:ℂ)^n*(u-q)*coord q β i j - (q:ℂ)*θ q n j*back q β i j) := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have he : cT q n (col q j) = θ q n j • col q j := cT_fullCol hq (by omega)
  change (((fullK q β n)⁻¹ * (D q X χ n)ᵀ) *ᵥ (fullK q β n).col j) i = _
  rw [← gauge_col,← mulVec_mulVec,D_gauge hq0 he hβ hX,← functional_apply]
  simp only [map_smul,map_add,map_sub,smul_eq_mul,functional_col hq hb,coord,back]

/-- Away from the diagonal only neighboring spectral indices are coupled. -/
theorem spectralD_tridiagonal (hq : 1 < q) (hb : β ≠ 0)
    (hβ : β^2 = χ / q) (hX : X^2 = (q:ℂ)^(n+1)*u) (i j : Fin (n+1)) :
    spectralD q X χ β n i j = (q:ℂ) * coord q β i j *
      (if i = j then (q:ℂ)^n * (u+1)
       else if i.val = j.val+1 then (q:ℂ)^n*u - q*((q:ℂ)^j.val)^2
       else if j.val = i.val+1 then (q:ℂ)^n*u - q*((q:ℂ)^(n-j.val))^2
       else 0) := by
  rw [spectralD_entry hq hb hβ hX]
  split
  next h =>
    subst i
    have hh := back_rel hq hb j j
    rw [ite_eq_left rfl] at hh
    have hq1 : (q:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
    apply mul_left_cancel₀ hq1
    linear_combination (q:ℂ) * hh
  next h =>
    have he : (q:ℂ)^n = (q:ℂ)^(n-j.val)*(q:ℂ)^j.val := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    split
    next ha =>
      have hh := (mul_eq_zero.mp (factor_down hq hb h)).resolve_left
        (fun hh ↦ (show j.val ≠ i.val+1 by omega) (step_index' hq (sub_eq_zero.mp hh)))
      rw [add_eq_zero_iff_eq_neg.mp hh,he,θ]
      ring
    next ha =>
      split
      next hd =>
        have hh := (mul_eq_zero.mp (factor_up hq hb h)).resolve_left
          (fun hh ↦ ha (step_index hq (sub_eq_zero.mp hh)))
        rw [sub_eq_zero.mp hh,he,θ]
        ring
      next hd =>
        obtain ⟨hc,hl⟩ := coord_outside hq hb h ha hd
        simp [hc,hl]

end RamifiedSiegelSeries.Gunji

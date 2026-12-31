module

public import RamifiedSiegelSeries.FullDiagonal
public import RamifiedSiegelSeries.GunjiUp

/-! # The q-Krawtchouk recurrence and the step-two operator -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {n : ℕ} {q : ℝ} {X χ β u : ℂ}

def θ (q : ℝ) (n j : ℕ) : ℂ := (q:ℂ)^(n-j) - (q:ℂ)^j
def Z (q : ℝ) (v : CVec n) : CVec n := fun i ↦ v i / (q:ℂ)^i.val
def lag (q : ℝ) (v : CVec n) : CVec n :=
  fun i ↦ ((q:ℂ)^i.val-1) * v ⟨i.val-1, by omega⟩ / (q:ℂ)^i.val
def gauge (β : ℂ) (v : CVec n) : CVec n := fun i ↦ β^i.val * v i

variable {v : CVec n} {μ : ℂ}

theorem cT_Z (hq : (q:ℂ) ≠ 0) (hv : cT q n v = μ • v) :
    cT q n (Z q v) =
      (μ / q) • Z q v + ((q:ℂ)-1/q) • lag q v := by
  funext i
  let l : Fin (n+1) := ⟨i.val-1, by omega⟩
  let r : Fin (n+1) := ⟨min (i.val+1) n, by omega⟩
  have hm : ((q:ℂ)^i.val-1) * Z q v l = (q:ℂ) * lag q v i := by
    by_cases h : i.val = 0
    · simp [h,lag]
    simp only [Z,lag,l]
    have hp : (q:ℂ)^i.val = q * (q:ℂ)^(i.val-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    rw [hp]
    field_simp
  have hp : ((q:ℂ)^n-(q:ℂ)^i.val) * Z q v r =
      (μ * Z q v i - lag q v i) / q := by
    have hi := congrFun hv i
    simp only [cT_apply,Pi.smul_apply,smul_eq_mul] at hi
    rw [Z,Z,lag]
    by_cases he : i.val = n
    · simp only [he,sub_self,zero_mul,add_zero] at hi ⊢
      rw [mul_div_assoc',hi,sub_self,zero_div]
    have hr : r.val = i.val + 1 := by simp [r, min_eq_left (show i.val+1 ≤ n by omega)]
    rw [hr,pow_succ, mul_div_assoc' μ,← sub_div, ← hi, add_sub_cancel_left]
    simp only [r]
    field_simp
  rw [cT_apply,hm,hp]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

private theorem lag_prev (hq : (q:ℂ) ≠ 0) (hv : cT q n v = μ • v) (i : Fin (n+1)) :
    ((q:ℂ)^i.val-1) * lag q v ⟨i.val-1, by omega⟩ =
      (q:ℂ) * μ * lag q v i -
        (q:ℂ) * ((q:ℂ)^i.val - 1) * ((q:ℂ)^n - (q:ℂ)^i.val/q) * Z q v i := by
  by_cases hi : i.val = 0
  · simp [lag,hi]
  have h := congrFun hv ⟨i.val-1, by omega⟩
  have he : min (i.val-1+1) n = i.val := by omega
  simp only [cT_apply,Pi.smul_apply,smul_eq_mul,he,Fin.eta] at h
  have hp : (q:ℂ)^i.val = q * (q:ℂ)^(i.val-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  simp only [lag,Z,hp,mul_div_cancel_left₀ _ hq]
  rw [eq_sub_of_add_eq h]
  field_simp

theorem cT_lag (hq : (q:ℂ) ≠ 0) (hv : cT q n v = μ • v) :
    cT q n (lag q v) =
      ((q:ℂ) * μ) • lag q v + (((q:ℂ)-1/q) * (q:ℂ)^n) • Z q v -
        (((q:ℂ)-1)*((q:ℂ)^n+1/q)) • v := by
  funext i
  have hp : ((q:ℂ)^n-(q:ℂ)^i.val) * lag q v ⟨min (i.val+1) n, by omega⟩ =
      ((q:ℂ)^n-(q:ℂ)^i.val) * ((q:ℂ)^(i.val+1)-1) / q * Z q v i := by
    by_cases hi : i.val = n
    · simp [hi]
    simp only [lag,Z,min_eq_left (show i.val+1 ≤ n by omega),Nat.add_sub_cancel,Fin.eta,pow_succ]
    field_simp
  rw [cT_apply,lag_prev hq hv,hp]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
  unfold Z
  field_simp
  ring

theorem D_gauge (hq : (q:ℂ) ≠ 0) (hv : cT q n v = μ • v)
    (hβ : β^2 = χ / q) (hX : X^2 = (q:ℂ)^(n+1) * u) :
    (D q X χ n)ᵀ *ᵥ gauge β v =
      gauge β ((q:ℂ) • ((((q:ℂ)^(n+1)+1) • v + ((q:ℂ)^n*(u-q)) • Z q v) -
        ((q:ℂ)*μ) • lag q v)) := by
  funext i
  have hc : χ = β^2 * q := by rw [hβ,div_mul_cancel₀ _ hq]
  let l : Fin (n+1) := ⟨i.val-1, by omega⟩
  let r : Fin (n+1) := ⟨i.val-2, by omega⟩
  have hoff : (∑ j : Fin (n+1), shift q χ j.val i.val * gauge β v j) =
      -(q:ℂ) * β^i.val * (((q:ℂ)^i.val-1) * lag q v l) := by
    rw [sum_eq_single r]
    · by_cases hi : 2 ≤ i.val
      · have ha : r.val+2 = i.val := by simp [r, Nat.sub_add_cancel hi]
        have hb : i.val-1 = r.val + 1 := by omega
        have he : i.val-1-1 = r.val := by omega
        simp only [shift,ha,ite_true,f,gauge,lag,l,hb,Nat.add_sub_cancel,Fin.eta,hc]
        rw [show β ^ i.val = β ^ r.val * β^2 by rw [← pow_add,ha],← ha]
        ring
      · have he : r.val+2 ≠ i.val := by omega
        have hl : l.val = 0 := by simp [l]; omega
        simp [shift,he,lag,hl]
    · intro j _ hj
      have he : j.val+2 ≠ i.val := by
        intro he
        apply hj
        ext
        simp [r,← he]
      simp [shift,he]
    · simp
  simp only [D,transpose_add,diagonal_transpose,add_mulVec,mulVec_diagonal,
    Pi.add_apply]
  change d q X i.val * gauge β v i + (∑ j : Fin (n+1), shift q χ j.val i.val * gauge β v j) = _
  rw [hoff,show ((q:ℂ)^i.val-1) * lag q v l = _ from lag_prev hq hv i]
  simp only [d,hX,gauge,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,pow_succ,Z]
  field_simp
  ring

end RamifiedSiegelSeries.Gunji

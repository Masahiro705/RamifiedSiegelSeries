module

public import RamifiedSiegelSeries.HasseBlocks

/-! # From the two parity blocks to the local difference coefficient -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Finset Insertion

variable {n e : ℕ} {κ ε : ℂ}

theorem count_extend (A : Fin n → ℕ) (e : ℕ) :
    count (extend A e) e = count A e + 1 := by
  rw [count,Fin.sum_univ_castSucc]
  simp [count]

theorem count_extend_next (A : Fin n → ℕ) (e : ℕ) :
    count (extend A e) (e+1) = count A (e+1) := by
  rw [count,Fin.sum_univ_castSucc]
  simp [count,show ¬e%2=(e+1)%2 by omega]

theorem block_extend (ε : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) (e : ℕ) (v : ℂ) :
    block ε (extend A e) (extend u v) e = block ε A u e * (ε*v) := by
  rw [block,Fin.prod_univ_castSucc]
  simp [block]

theorem block_extend_next (ε : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) (e : ℕ) (v : ℂ) :
    block ε (extend A e) (extend u v) (e+1) = block ε A u (e+1) := by
  rw [block,Fin.prod_univ_castSucc]
  simp [block,show ¬e%2=(e+1)%2 by omega]

theorem extend_sq {u : Fin n → ℂ} {v : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1) :
    ∀ i, (extend u v i)^2=1 := by
  intro i
  cases i using Fin.lastCases <;> simp [hu,hv]

theorem count_even_dim (A : Fin n → ℕ) (hn : n%2=0) (e : ℕ) :
    count A e%2 = (∑ i, A i)%2 := by
  rw [count_mod,oddCount_mod,Nat.add_mod,Nat.mul_mod,hn]
  simp

theorem twist_sq (hk : κ^2=1) (A : Fin n → ℕ) {u : Fin n → ℂ} (hu : ∀ i, u i^2=1)
    (hd : (∑ i, A i)%2=1) : starValue κ A u ^ 2 = 1 := by
  rw [starValue,ite_eq_left hd,unitDisc,mul_pow,hk,mul_pow,← pow_mul,Nat.mul_comm,
    pow_mul,hk,one_pow,prod_sq hu,one_mul,one_mul]

theorem twist_block (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} (hu : ∀ i, u i^2=1) (hn : n%2=0) (hd : (∑ i, A i)%2=1) (e : ℕ) :
    block ε A u e = starValue κ A u * block ε A u (e+1) := by
  have hs : block ε A u (e+1)^2 = κ := by
    rw [block_sq hε A hu,pow_odd hk ((count_even_dim A hn _).trans hd)]
  have hk0 : κ ≠ 0 := by intro h; simp [h] at hk
  have hb : block ε A u (e+1) ≠ 0 := by intro h; simp [h,hk0.symm] at hs
  have hp : ε^n = κ^(n/2) := by rw [← hε,← pow_mul,show 2*(n/2)=n by omega]
  apply mul_right_cancel₀ hb
  rw [block_mul,hp,mul_assoc,← sq,hs,starValue,ite_eq_left hd,unitDisc]
  linear_combination -κ^(n/2) * (∏ i, u i) * hk

theorem even_dimension (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} {v : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1) (hn : n%2=1)
    (e : ℕ) :
    let d := (∑ i, A i) + e
    let x := starValue κ (extend A e) (extend u v)
    let h := ε * eta κ A u
    (count A e%2=1 ∧ count A (e+1)%2=0 ∧ d%2=0 ∧ x=0 ∧ block ε A u e = h) ∨
    (count A e%2=0 ∧ count A (e+1)%2=1 ∧ d%2=1 ∧ x^2=1 ∧ block ε A u (e+1) = h ∧
      block ε A u e * (ε*v) = x*h) := by
  intro d x h
  have hn' : (n+1)%2=0 := by omega
  have hpar := count_even_dim (extend A e) hn' e
  have hs : (∑ i, extend A e i) = d := by rw [Fin.sum_univ_castSucc]; simp [d]
  rw [count_extend,hs] at hpar
  have hc := count_add A e
  by_cases hb : count A e%2=1
  · left
    refine ⟨hb,by omega,by omega,?_,block_eta hk hε A hu hn hb⟩
    unfold x; rw [starValue,ite_eq_right (by omega)]
  right
  have hb' : count A (e+1)%2=1 := by omega
  have hd' : (∑ i, extend A e i)%2=1 := by omega
  have hη := block_eta hk hε A hu hn hb'
  refine ⟨by omega,hb',by omega,twist_sq hk _ (extend_sq hu hv) hd',hη,?_⟩
  have hx := twist_block hk hε (extend A e) (extend_sq hu hv) hn' hd' e
  rw [block_extend,block_extend_next,hη] at hx
  exact hx

theorem odd_dimension (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} {v : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1) (hn : n%2=0) (e : ℕ) :
    let d := ∑ i, A i
    let x := starValue κ A u
    let h := ε * eta κ (extend A e) (extend u v)
    (count A e%2=0 ∧ count A (e+1)%2=0 ∧ d%2=0 ∧ x=0 ∧ block ε A u e * (ε*v) = h) ∨
    (count A e%2=1 ∧ count A (e+1)%2=1 ∧ d%2=1 ∧ x^2=1 ∧ block ε A u (e+1) = h ∧
      block ε A u e = x*h) := by
  intro d x h
  have hn' : (n+1)%2=1 := by omega
  have hc := count_even_dim A hn e
  have hc' := count_even_dim A hn (e+1)
  by_cases hd : (∑ i, A i)%2=1
  · right
    have hb : count (extend A e) (e+1)%2=1 := by rw [count_extend_next,hc',hd]
    have hη := block_eta hk hε (extend A e) (extend_sq hu hv) hn' hb
    rw [block_extend_next] at hη
    refine ⟨hc.trans hd,hc'.trans hd,hd,twist_sq hk A hu hd,hη,?_⟩
    rw [twist_block hk hε A hu hn hd e,hη]
  left
  have hb : count (extend A e) e%2=1 := by rw [count_extend]; omega
  have hη := block_eta hk hε (extend A e) (extend_sq hu hv) hn' hb
  rw [block_extend] at hη
  exact ⟨by omega,by omega,by omega,by simp [x,starValue,hd],hη⟩

end RamifiedSiegelSeries.Hasse

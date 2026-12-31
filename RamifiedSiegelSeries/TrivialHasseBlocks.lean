module

public import RamifiedSiegelSeries.HasseLayers
public import RamifiedSiegelSeries.TrivialRecursion

/-!
# The even-sized valuation block and Gunji's untwisted Hasse factor

In odd dimension the block of even cardinality is ζ. In even dimension,
when both blocks have even cardinality, their quotient is the character
of the unit part of the signed discriminant.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse.Trivial
open Finset Insertion

variable {n e : ℕ} {κ ε : ℂ}

def discValue (κ : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ :=
  if (∑ i, A i)%2=0 then unitDisc κ u else 0

theorem unitDisc_sq (hk : κ^2=1) {u : Fin n → ℂ} (hu : ∀ i, u i^2=1) :
    unitDisc κ u ^ 2 = 1 := by
  rw [unitDisc,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hk,one_pow,prod_sq hu,one_mul]

theorem discValue_sq (hk : κ^2=1) (A : Fin n → ℕ) {u : Fin n → ℂ} (hu : ∀ i, u i^2=1)
    (hd : (∑ i, A i)%2=0) : discValue κ A u ^ 2 = 1 := by
  rw [discValue,ite_eq_left hd,unitDisc_sq hk hu]

theorem block_zeta (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} (hu : ∀ i, u i^2=1) (hn : n%2=1) {e : ℕ} (hs : count A e%2=0) :
    block ε A u e = zeta κ A u := by
  have ho : count A (e+1)%2=1 := by have := count_add A e; omega
  have he := block_mul ε A u e
  rw [block_eta hk hε A hu hn ho,eps_odd hε hn,mul_assoc ε,← unitDisc,eta] at he
  have hne : ε * unitDisc κ u ≠ 0 := by
    have he' : ε ≠ 0 := by intro h; simp [← hε,h] at hk
    have hd : unitDisc κ u ≠ 0 := by intro h; have := unitDisc_sq hk hu; simp [h] at this
    exact mul_ne_zero he' hd
  have hb : block ε A u e ^ 2 = 1 := by rw [block_sq hε A hu,pow_even hk hs]
  apply mul_right_cancel₀ hne
  linear_combination -block ε A u e * he + (ε * unitDisc κ u * zeta κ A u) * hb

theorem disc_block (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} (hu : ∀ i, u i^2=1) (hn : n%2=0) (hd : (∑ i, A i)%2=0) (e : ℕ) :
    block ε A u e = discValue κ A u * block ε A u (e+1) := by
  have hs : block ε A u (e+1)^2 = 1 := by
    rw [block_sq hε A hu,pow_even hk ((count_even_dim A hn _).trans hd)]
  have hb : block ε A u (e+1) ≠ 0 := by intro h; simp [h] at hs
  have hp : ε^n = κ^(n/2) := by rw [← hε,← pow_mul,show 2*(n/2)=n by omega]
  apply mul_right_cancel₀ hb
  rw [block_mul,hp,mul_assoc,← sq,hs,discValue,ite_eq_left hd,unitDisc,mul_one]

theorem even_dimension (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} {v : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1) (hn : n%2=1)
    (e : ℕ) :
    let d := (∑ i, A i) + e
    let x := discValue κ (extend A e) (extend u v)
    let h := zeta κ A u
    (count A e%2=0 ∧ count A (e+1)%2=1 ∧ d%2=1 ∧ x=0 ∧ block ε A u e = h) ∨
    (count A e%2=1 ∧ count A (e+1)%2=0 ∧ d%2=0 ∧ x^2=1 ∧ block ε A u (e+1) = h ∧
      block ε A u e * (ε*v) = x*h) := by
  intro d x h
  have hn' : (n+1)%2=0 := by omega
  have hpar := count_even_dim (extend A e) hn' e
  have hs : (∑ i, extend A e i) = d := by rw [Fin.sum_univ_castSucc]; simp [d]
  rw [count_extend,hs] at hpar
  have hc := count_add A e
  by_cases hb : count A e%2=0
  · left
    refine ⟨hb,by omega,by omega,?_,block_zeta hk hε A hu hn hb⟩
    unfold x; rw [discValue,ite_eq_right (by omega)]
  right
  have hb' : count A (e+1)%2=0 := by omega
  have hd' : (∑ i, extend A e i)%2=0 := by omega
  have hη := block_zeta hk hε A hu hn hb'
  refine ⟨by omega,hb',by omega,discValue_sq hk _ (extend_sq hu hv) hd',hη,?_⟩
  have hx := disc_block hk hε (extend A e) (extend_sq hu hv) hn' hd' e
  rw [block_extend,block_extend_next,hη] at hx
  exact hx

theorem odd_dimension (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} {v : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1) (hn : n%2=0) (e : ℕ) :
    let d := ∑ i, A i
    let x := discValue κ A u
    let h := zeta κ (extend A e) (extend u v)
    (count A e%2=1 ∧ count A (e+1)%2=1 ∧ d%2=1 ∧ x=0 ∧ block ε A u e * (ε*v) = h) ∨
    (count A e%2=0 ∧ count A (e+1)%2=0 ∧ d%2=0 ∧ x^2=1 ∧ block ε A u (e+1) = h ∧
      block ε A u e = x*h) := by
  intro d x h
  have hn' : (n+1)%2=1 := by omega
  have hc := count_even_dim A hn e
  have hc' := count_even_dim A hn (e+1)
  by_cases hd : (∑ i, A i)%2=0
  · right
    have hb : count (extend A e) (e+1)%2=0 := by rw [count_extend_next,hc',hd]
    have hη := block_zeta hk hε (extend A e) (extend_sq hu hv) hn' hb
    rw [block_extend_next] at hη
    refine ⟨hc.trans hd,hc'.trans hd,hd,discValue_sq hk A hu hd,hη,?_⟩
    rw [disc_block hk hε A hu hn hd e,hη]
  left
  have hb : count (extend A e) e%2=0 := by rw [count_extend]; omega
  have hη := block_zeta hk hε (extend A e) (extend_sq hu hv) hn' hb
  rw [block_extend] at hη
  exact ⟨by omega,by omega,by omega,by simp [x,discValue,hd],hη⟩

end RamifiedSiegelSeries.Hasse.Trivial

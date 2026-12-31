module

public import RamifiedSiegelSeries.HasseSymbol

/-!
# The odd-sized parity block

In odd dimension the two blocks of coordinates of even and odd
valuation have opposite cardinality parity. Multiplying εχ(αᵢ)
over the unique block of odd cardinality gives εη. In even dimension,
if both blocks have odd cardinality, their quotient gives the
primitive twist at the ramified place.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Finset

variable {n : ℕ} {κ ε : ℂ}

def count (A : Fin n → ℕ) (e : ℕ) : ℕ :=
  ∑ i, if A i%2=e%2 then 1 else 0

def block (ε : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) (e : ℕ) : ℂ :=
  ∏ i, if A i%2=e%2 then ε*u i else 1

theorem count_add (A : Fin n → ℕ) (e : ℕ) :
    count A e + count A (e+1) = n := by
  rw [count,count,← sum_add_distrib]
  trans ∑ _ : Fin n, 1
  · refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  simp

theorem count_odd {e : ℕ} (he : e%2=1) (A : Fin n → ℕ) : count A e = oddCount A := by
  unfold count oddCount
  refine sum_congr rfl fun i _ => ?_
  split <;> omega

theorem count_even {e : ℕ} (he : e%2=0) (A : Fin n → ℕ) : count A e = n - oddCount A := by
  have h := count_add A e
  rw [count_odd (show (e+1)%2=1 by omega)] at h
  omega

theorem count_mod {e : ℕ} (A : Fin n → ℕ) :
    count A e%2 = (oddCount A + n*((e+1)%2))%2 := by
  by_cases he : e%2=1
  · rw [count_odd he,show (e+1)%2=0 by omega]
    simp
  have h := oddCount_le A
  rw [count_even (show e%2=0 by omega),show (e+1)%2=1 by omega,mul_one]
  omega

theorem block_mul (ε : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) (e : ℕ) :
    block ε A u e * block ε A u (e+1) = ε^n * ∏ i, u i := by
  rw [block,block,← prod_mul_distrib]
  trans ∏ i, ε*u i
  · refine prod_congr rfl fun i _ => ?_
    split_ifs <;> first | omega | ring
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem block_split (ε : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) (e : ℕ) :
    block ε A u e = ε^(count A e) * ∏ i, if A i%2=e%2 then u i else 1 := by
  rw [block,count,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp

theorem block_sq (hε : ε^2=κ) (A : Fin n → ℕ) {u : Fin n → ℂ} (hu : ∀ i, u i^2=1)
    (e : ℕ) : block ε A u e ^ 2 = κ^(count A e) := by
  rw [block_split,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hε,
    prod_sq (u := fun i => if A i%2=e%2 then u i else 1) (by intro; split <;> simp [hu]),mul_one]

theorem tau_mod (o : ℕ) : tau o % 2 = (o/2 + o%2)%2 := by
  rcases (show o=2*(o/2) ∨ o=2*(o/2)+1 by omega) with h|h
  · have hh : tau o = (o/2)*(o+1) := by
      unfold tau
      conv_lhs => lhs; lhs; rw [h]
      rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [hh,Nat.mul_mod,show (o+1)%2=1 by omega]
    omega
  · have hh : tau o = o*(o/2+1) := by
      unfold tau
      rw [show o*(o+1)=2*(o*(o/2+1)) by
        calc
          _ = o*(2*(o/2+1)) := by rw [show o+1=2*(o/2+1) by omega]
          _ = _ := by ring,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [hh,Nat.mul_mod,show o%2=1 by omega]
    omega

theorem eta_even_count (hk : κ^2=1) (A : Fin n → ℕ) {u : Fin n → ℂ} (hu : ∀ i, u i^2=1)
    (hn : n%2=1) (ho : oddCount A%2=0) :
    eta κ A u = κ^((n-oddCount A)/2) * evenProd A u := by
  have he : κ^(n/2) * κ^(tau (oddCount A)) = κ^((n-oddCount A)/2) := by
    have := oddCount_le A
    rw [← pow_add,pow_mod hk,pow_mod hk ((n-oddCount A)/2)]
    congr 1
    have := tau_mod (oddCount A)
    omega
  rw [eta,zeta,invariant_eq κ A u hu,pow_even (prod_sq hu) ho,hilbert,oddCount_mod,ho]
  simp only [mul_zero,pow_zero,mul_one,unitDisc,← oddProd_mul_evenProd A u,← he]
  linear_combination κ^(n/2) * κ^(tau (oddCount A)) * evenProd A u * oddProd_sq A hu

theorem eta_odd_count (hk : κ^2=1) (A : Fin n → ℕ) {u : Fin n → ℂ} (hu : ∀ i, u i^2=1)
    (ho : oddCount A%2=1) : eta κ A u = κ^(oddCount A/2) * oddProd A u := by
  have he : κ^(tau (oddCount A)) * κ = κ^(oddCount A/2) := by
    rw [← pow_succ,pow_mod hk,pow_mod hk (oddCount A/2)]
    congr 1
    have := tau_mod (oddCount A)
    omega
  rw [eta,zeta,invariant_eq κ A u hu,pow_odd (prod_sq hu) ho,hilbert,oddCount_mod,ho]
  simp only [mul_one,pow_one,unitDisc,← he]
  have hs : (κ^(n/2))^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hk,one_pow]
  calc
    _ = (κ^(n/2))^2 * ((∏ i, u i)^2)^2 * (κ^(tau (oddCount A))*κ*oddProd A u) := by ring
    _ = _ := by rw [hs,prod_sq hu]; ring

theorem eps_odd (hε : ε^2=κ) {o : ℕ} (ho : o%2=1) : ε^o = ε * κ^(o/2) := by
  rw [← hε,← pow_mul,← pow_succ']
  congr 1
  omega

theorem block_eta (hk : κ^2=1) (hε : ε^2=κ) (A : Fin n → ℕ)
    {u : Fin n → ℂ} (hu : ∀ i, u i^2=1) (hn : n%2=1) {e : ℕ} (hs : count A e%2=1) :
    block ε A u e = ε * eta κ A u := by
  rw [block_split,eps_odd hε hs,mul_assoc]
  congr 1
  rcases (show e%2=0 ∨ e%2=1 by omega) with h|h
  · rw [count_even h] at hs ⊢
    rw [eta_even_count hk A hu hn (by omega),evenProd]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> first | omega | rfl
  rw [count_odd h] at hs ⊢
  rw [eta_odd_count hk A hu hs,oddProd]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  split <;> rename_i hc
  · rw [hc,h,pow_one]
  rw [show A i%2=0 by omega,pow_zero]

end RamifiedSiegelSeries.Hasse

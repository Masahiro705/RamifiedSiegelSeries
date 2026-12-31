module

public import RamifiedSiegelSeries.GunjiStep

/-!
# Odd-residue Hilbert symbols and Gunji's Hasse convention

In a diagonal presentation the data are valuations and quadratic
characters of unit parts. We use the explicit odd-prime Hilbert symbol
on these data. The product includes the diagonal pairs as in Gunji,
arXiv:2504.17245 §3.1. The factor (−1,−1) is 1 in odd residue
characteristic. The sign of the discriminant contributes κ^(n/2),
since 4 is a unit square.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Finset

variable {n : ℕ} {κ : ℂ}

/-- Hilbert symbol of π^a α and π^b β, with x=χ(α), y=χ(β), κ=χ(−1). -/
def hilbert (κ : ℂ) (a : ℕ) (x : ℂ) (b : ℕ) (y : ℂ) : ℂ :=
  κ^((a%2)*(b%2)) * x^(b%2) * y^(a%2)

/-- Hasse invariant with the diagonal included. -/
def invariant (κ : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j, if i ≤ j then hilbert κ (A i) (u i) (A j) (u j) else 1

def unitDisc (κ : ℂ) (u : Fin n → ℂ) : ℂ := κ^(n/2) * ∏ i, u i

def zeta (κ : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ :=
  invariant κ A u * hilbert κ (∑ i, A i) (∏ i, u i) (∑ i, A i) (unitDisc κ u)

/-- The odd-dimensional expression for η. -/
def eta (κ : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ :=
  unitDisc κ u * zeta κ A u

/-- Local value of the primitive quadratic twist in even dimension. -/
def starValue (κ : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ :=
  if (∑ i, A i) % 2 = 1 then κ * unitDisc κ u else 0

def oddCount (A : Fin n → ℕ) : ℕ := ∑ i, A i % 2
def oddProd (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ := ∏ i, u i^(A i%2)
def evenProd (A : Fin n → ℕ) (u : Fin n → ℂ) : ℂ := ∏ i, if A i%2=1 then 1 else u i

theorem oddCount_le (A : Fin n → ℕ) : oddCount A ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, 1 := sum_le_sum fun i _ => by omega
    _ = n := by simp

theorem oddCount_mod (A : Fin n → ℕ) : (∑ i, A i) % 2 = oddCount A % 2 := by
  exact Finset.sum_nat_mod _ 2 A

theorem oddProd_mul_evenProd (A : Fin n → ℕ) (u : Fin n → ℂ) :
    oddProd A u * evenProd A u = ∏ i, u i := by
  rw [oddProd,evenProd,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases (show A i%2=0 ∨ A i%2=1 by omega) with h|h <;> simp [h]

theorem prod_sq {u : Fin n → ℂ} (hu : ∀ i, u i^2=1) : (∏ i, u i)^2=1 := by
  rw [← prod_pow]
  simp [hu]

theorem oddProd_sq (A : Fin n → ℕ) {u : Fin n → ℂ} (hu : ∀ i, u i^2=1) :
    oddProd A u ^ 2 = 1 := by
  unfold oddProd
  apply prod_sq
  intro i
  rw [← pow_mul,Nat.mul_comm,pow_mul,hu,one_pow]

theorem pow_mod {x : ℂ} (hx : x^2=1) (a : ℕ) : x^a = x^(a%2) := by
  conv_lhs => rw [← Nat.mod_add_div a 2,pow_add,pow_mul,hx,one_pow,mul_one]

theorem pow_even {x : ℂ} (hx : x^2=1) {a : ℕ} (ha : a%2 = 0) : x^a = 1 := by
  rw [pow_mod hx,ha,pow_zero]

theorem pow_odd {x : ℂ} (hx : x^2=1) {a : ℕ} (ha : a%2 = 1) : x^a = x := by
  rw [pow_mod hx,ha,pow_one]

def tau (o : ℕ) := o*(o+1)/2

theorem tau_step (o : ℕ) : tau (o+1) = tau o + o + 1 := by
  unfold tau
  rw [show (o+1)*(o+1+1)=o*(o+1)+2*(o+1) by ring]
  omega

private theorem invariant_cons (a : ℕ) {v : ℂ} (hv : v^2=1)
    (A : Fin n → ℕ) (u : Fin n → ℂ) (κ : ℂ) :
    invariant κ (Fin.cons a A) (Fin.cons v u) =
      κ^(a%2) * (κ^((a%2)*oddCount A) * v^(oddCount A) * (∏ i, u i)^(a%2)) *
        invariant κ A u := by
  rw [invariant, Fin.prod_univ_succ,Fin.prod_univ_succ]
  have hself : hilbert κ a v a v = κ^(a%2) := by
    rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> simp [hilbert,h,mul_assoc,← sq,hv]
  simp only [le_refl,ite_true,Fin.cons_zero,Fin.cons_succ,hself,Fin.zero_le]
  congr 1
  · congr 1
    simp only [hilbert,prod_mul_distrib,prod_pow,← Finset.prod_pow_eq_pow_sum,oddCount,
      Finset.mul_sum]
  · unfold invariant
    refine prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    simp

theorem invariant_eq (κ : ℂ) (A : Fin n → ℕ) (u : Fin n → ℂ) (hu : ∀ i, u i^2=1) :
    invariant κ A u = κ^(tau (oddCount A)) * (∏ i, u i)^(oddCount A) * oddProd A u := by
  induction n with
  | zero => simp [invariant,oddCount,tau,oddProd]
  | succ n ih =>
    let B := Fin.tail A
    let w := Fin.tail u
    have hh := ih B w (fun i => hu i.succ)
    conv_lhs => rw [← Fin.cons_self_tail A,← Fin.cons_self_tail u]
    rw [invariant_cons (A 0) (hu 0) B w,hh]
    have ho : oddCount A = A 0%2 + oddCount B := Fin.sum_univ_succ _
    have hp : (∏ i, u i) = u 0 * ∏ i, w i := Fin.prod_univ_succ _
    have hd : oddProd A u = u 0^(A 0%2) * oddProd B w := Fin.prod_univ_succ _
    rw [ho,hp,hd]
    rcases (show A 0%2=0 ∨ A 0%2=1 by omega) with h|h
    · simp [h,mul_pow,mul_assoc,mul_left_comm,mul_comm]
    · rw [h,one_mul,add_comm 1,tau_step,pow_add κ (tau _ + _),pow_add κ (tau _),
        mul_pow,pow_succ (u 0),pow_succ (∏ i, w i)]
      simp only [pow_one]
      ring_nf
      rw [hu]
      ring

end RamifiedSiegelSeries.Hasse

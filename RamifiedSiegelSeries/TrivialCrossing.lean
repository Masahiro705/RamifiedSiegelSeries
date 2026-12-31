module

public import RamifiedSiegelSeries.TrivialUnitFactor

/-!
# Compatibility at two neighboring exponents

The two ways of lowering at a tie must give the same answer. The scalar
identities below express this compatibility before summing any matrices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Finset Insertion
open scoped Classical

theorem crossing (q w t P Q a b : ℂ) (c d : Prop) [Decidable c] [Decidable d]
    (hq : q ≠ 0)
    (hs : P^2*w*(if c then q else a^2) = Q^2*(if d then q else b^2)) :
    let U := 1-q⁻¹
    let A := fun (x R S : ℂ) =>
      R*(if c then 1-x/q else a/q*(x-1)) + S*(if d then U else 0)
    let B := fun (x R S : ℂ) =>
      S*(if d then 1-x/q else b/q*(x-1)) + R*x*(if c then U else 0)
    let C := P*t*(if c then 1-w else a/q*(q*w-1)) + Q*t*b*(if ¬d then U else 0)
    let D := Q*t*(if d then 1-w else b/q*(q*w-1)) + P*w*t*a*(if ¬c then U else 0)
    C*B w P Q = D*A w P Q ∧
      (A (q^2*w) (t*P) (t*q*Q) - B (q^2*w) (t*P) (t*q*Q)) * (1-w) =
        (C-D)*(1-q^2*w) := by
  dsimp only
  by_cases hc : c <;> by_cases hd : d <;>
    simp only [hc,hd,not_true,not_false_eq_true,ite_true,ite_false] at hs ⊢ <;>
    constructor
  all_goals
    first
    | (solve | field_simp; ring)
    | (linear_combination (norm := (field_simp; ring)) -(q-1)*(w-1)*t/q^2 * hs)

variable {p : Params} {m e : ℕ} {A : Fin m → ℕ} {u : Fin m → ℂ} {v : ℂ}

theorem layer_sq (hπ : p.pi = 1) (hg : p.g^4 = 1) (hu : ∀ i, u i^2 = 1)
    (hv : v^2 = 1) (A : Fin m → ℕ) (e : ℕ) :
    Insertion.P p A u e ^ 2 * (if (r A e+1)%2=1 then p.q else (p.z*p.g*v)^2) =
      (p.T^e*p.z^((∑ i, A i)+e*(m+2)))^2 * p.q := by
  have hh : (∏ i, if (e-A i)%2=1 then p.g*u i else 1)^2 = (p.g^2)^(r A e) := by
    rw [← prod_pow,r,← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => by split <;> simp [mul_pow,hu]
  rw [Insertion.P,hπ,one_mul,mul_pow,hh,mul_assoc]
  congr 1
  split
  · rw [show r A e = 2*(r A e/2) by omega,pow_mul,show (p.g^2)^2 = 1 by rw [← pow_mul]; exact hg,one_pow,one_mul]
  rw [mul_pow,mul_pow,hv,mul_one,Params.q,mul_left_comm,
    ← pow_succ,show r A e+1 = 2*(r A e/2+1) by omega,pow_mul,show (p.g^2)^2 = 1 by rw [← pow_mul]; exact hg,one_pow,mul_one]

theorem P_cons (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v : ℂ) (d k : ℕ) :
    Insertion.P p (Fin.cons d A) (Fin.cons v u) k =
      Insertion.P p A u k * p.z^(d+k) * (if (k-d)%2=1 then p.g*v else 1) := by
  simp only [Insertion.P,Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [show d + (∑ i, A i) + k*(m+1+2) = (∑ i, A i) + k*(m+2) + (d+k) by ring,
    pow_add p.z]
  ring

theorem r_cons (A : Fin m → ℕ) (d k : ℕ) :
    r (Fin.cons d A) k = (if (k-d)%2=1 then 1 else 0) + r A k := by
  simp only [r,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

end RamifiedSiegelSeries.Local.Trivial

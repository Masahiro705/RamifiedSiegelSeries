module

public import RamifiedSiegelSeries.TrivialMix
public import RamifiedSiegelSeries.TrivialDescent

/-! # From rank polynomials to the characteristic coordinates -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion
open Gunji.Trivial

variable {m : ℕ}

open Polynomial in
private theorem transfer {I J : Type*} [Fintype I] [Fintype J] (u : I → ℕ) (v : J → ℕ)
    (a : I → ℂ) (b c d : J → ℂ)
    (he : ∀ Y : ℂ, ∑ i, Y^(u i) * a i =
      ∑ j, (Y^(v j)*b j + Y^(v j+1)*c j + Y^(v j+2)*d j))
    (w : ℕ → ℂ) :
    ∑ i, w (u i) * a i =
      ∑ j, (w (v j)*b j + w (v j+1)*c j + w (v j+2)*d j) := by
    have h : ∑ i, monomial (u i) (a i) = ∑ j, (monomial (v j) (b j) +
        monomial (v j+1) (c j) + monomial (v j+2) (d j)) := by
      apply Polynomial.funext
      intro Y
      simpa only [eval_finsetSum,eval_monomial,eval_add,mul_comm] using he Y
    let L := Polynomial.lsum (fun i => w i • LinearMap.id : ℕ → ℂ →ₗ[ℂ] ℂ)
    have hL (i : ℕ) (z : ℂ) : L (monomial i z) = w i*z := by
      rw [show L (monomial i z) = (monomial i z).sum (fun k a => w k * a) by rfl,
        sum_monomial_index z (fun k a => w k * a) (mul_zero _)]
    simpa only [map_sum,map_add,hL] using congrArg L h

private theorem descent_expansion {p : Params} {X : ℂ} (hq : p.q ≠ 0) (hx : X ≠ 0)
    (ht : p.T = X⁻¹) (v : CVec m) (Y : ℂ) :
    X^2 * descent p m (rankSum v) Y =
      ∑ j : Fin (m+1),
        (Y^(m-j.val)*((X^2-p.q^(j.val+2))*v j) +
         Y^(m-j.val+1)*((p.q-1)*(X+p.q^(j.val+1))*v j) +
         Y^(m-j.val+2)*(p.q*(p.q^j.val-1)*v j)) := by
  rw [descent,rankSum,rankSum,mul_add]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : scale p m * ((Y/p.q)^(m-j.val) * v j) =
      p.q^(j.val+1)*p.T^2*(Y^(m-j.val)*v j) := by
    rw [scale,div_pow,show p.q^(m+1) = p.q^(j.val+1)*p.q^(m-j.val) by
      rw [← pow_add];congr 1;omega]
    field_simp
  rw [show scale p m * (Y-1)*(Y+p.q)*((Y/p.q)^(m-j.val) * v j) =
      (Y-1)*(Y+p.q)*(scale p m*((Y/p.q)^(m-j.val) * v j)) by ring,
    he,ht,pow_add Y _ 1,pow_add Y _ 2,pow_add p.q _ 2,pow_succ p.q j.val]
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem transfer_descent {p : Params} {X H : ℂ} (hq : p.q ≠ 0) (hx : X ≠ 0)
    (ht : p.T = X⁻¹) (x : CVec (m+1)) (y v : CVec m)
    (he : ∀ Y : ℂ, (1-scale p (m+1))*rankSum x Y + H*Y*rankSum y Y =
      descent p m (rankSum v) Y)
    (w : ℕ → ℂ) :
    (X^2-p.q^(m+2)) * (∑ i : Fin (m+2), w i.val * x i) + X^2*H *
      (∑ j : Fin (m+1), w j.val * y j) =
      ∑ j : Fin (m+1), ((X^2-p.q^(j.val+2))*w (j.val+1) +
        (p.q-1)*(X+p.q^(j.val+1))*w j.val + p.q*(p.q^j.val-1)*w (j.val-1))*v j := by
  have hg (Y : ℂ) : ∑ i : Fin (m+2), Y^(m+1-i.val)*((X^2-p.q^(m+2))*x i) =
      ∑ j : Fin (m+1), (Y^(m-j.val)*((X^2-p.q^(j.val+2))*v j) +
        Y^(m-j.val+1)*((p.q-1)*(X+p.q^(j.val+1))*v j - X^2*H*y j) +
        Y^(m-j.val+2)*(p.q*(p.q^j.val-1)*v j)) := by
    have h := congrArg (X^2 * ·) (he Y)
    rw [descent_expansion hq hx ht,mul_add,← mul_assoc,
      show X^2*(1-scale p (m+1)) = X^2-p.q^(m+2) by rw [scale,ht]; field_simp] at h
    rw [show (∑ i : Fin (m+2), Y^(m+1-i.val)*((X^2-p.q^(m+2))*x i)) =
        (X^2-p.q^(m+2))*rankSum x Y by
          rw [rankSum,mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _,
      eq_sub_of_add_eq h,rankSum,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [pow_succ Y (m-j.val)]; ring
  have h := transfer (fun i : Fin (m+2) => m+1-i.val) (fun j : Fin (m+1) => m-j.val)
    (fun i => (X^2-p.q^(m+2))*x i) (fun j => (X^2-p.q^(j.val+2))*v j)
    (fun j => (p.q-1)*(X+p.q^(j.val+1))*v j - X^2*H*y j)
    (fun j => p.q*(p.q^j.val-1)*v j) hg (fun k => w (m+1-k))
  rw [show (X^2-p.q^(m+2)) * (∑ i : Fin (m+2), w i.val * x i) =
      ∑ i : Fin (m+2), w (m+1-(m+1-i.val)) * ((X^2-p.q^(m+2))*x i) by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by
          rw [Nat.sub_sub_self (by omega)];ring,
    h,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show m+1-(m-j.val) = j.val+1 by omega,
    show m+1-(m-j.val+1)=j.val by omega,show m+1-(m-j.val+2)=j.val-1 by omega]
  ring

end RamifiedSiegelSeries.Local.Trivial

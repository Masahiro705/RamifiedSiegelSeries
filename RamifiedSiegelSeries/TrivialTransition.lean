module

public import RamifiedSiegelSeries.TrivialCrossing

/-! # The adjacent-exponent relation for the three-layer coefficient -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Finset Insertion
open scoped Classical

variable {p : Params} {m e : ℕ} {A : Fin m → ℕ} {u : Fin m → ℂ} {a b : ℂ}

def scale (p : Params) (n : ℕ) := p.q^(n+1)*p.T^2

theorem scale_succ (p : Params) (n : ℕ) : scale p (n+1) = p.q*scale p n := by
  rw [scale,scale,pow_succ p.q (n+1)]
  ring

theorem scale_raise (p : Params) (n : ℕ) : scale (raiseParam p) n = p.q^2*scale p n := by
  simp only [scale,raiseParam,Params.q]; ring

theorem P_raise (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (k : ℕ) :
    Insertion.P (raiseParam p) A u k = p.q^k * Insertion.P p A u k := by
  simp only [Insertion.P,raiseParam,mul_pow]; ring

private theorem step_form (p : Params) (hz : p.z ≠ 0) (A : Fin m → ℕ)
    (u : Fin m → ℂ) (v : ℂ) (e : ℕ) :
    stepCoefficient p u v A e =
      Insertion.P p A u (e+1) * (if (r A (e+1)+1)%2=1 then 1-scale p (m+1)/p.q
        else p.z*p.g*v/p.q*(scale p (m+1)-1)) +
      Insertion.P p A u (e+2) * (if (r A (e+2)+1)%2=1 then 1-p.q⁻¹ else 0) := by
  rw [stepCoefficient,U,scale_succ]
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  rw [mul_div_cancel_left₀ _ hq,scale]
  have hl : Insertion.L p v = p.z*p.g*v/p.q := by unfold Insertion.L Params.q; field_simp
  rw [hl,← mul_assoc,show p.q*p.q^(m+1) = p.q^(m+2) by rw [pow_succ p.q (m+1),mul_comm]]

set_option maxHeartbeats 900000 in
theorem step_cross (hz : p.z ≠ 0) (hπ : p.pi = 1) (hg : p.g^4 = 1)
    (hu : ∀ i, u i^2 = 1) (ha : a^2 = 1) (hb : b^2 = 1) (hA : ∀ i, A i ≤ e+1) :
    let C := stepCoefficient p (Fin.cons b u) a (Fin.cons (e+1) A) e
    let D := stepCoefficient p (Fin.cons a u) b (Fin.cons e A) (e+1)
    C * stepCoefficient p u b A (e+1) = D * stepCoefficient p u a A e ∧
      (stepCoefficient (raiseParam p) u a A e - stepCoefficient (raiseParam p) u b A (e+1)) *
        (1-scale p (m+1)) = (C-D) * (1-scale (raiseParam p) (m+1)) := by
  let P := Insertion.P p A u (e+1)
  let Q := Insertion.P p A u (e+2)
  let W := scale p (m+1)
  let t := p.q^(e+1)
  let c := (r A (e+1)+1)%2=1
  let d := (r A (e+2)+1)%2=1
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  have hs : P^2*W*(if c then p.q else (p.z*p.g*a)^2) =
      Q^2*(if d then p.q else (p.z*p.g*b)^2) := by
    unfold P Q W c d
    rw [mul_right_comm _ (scale _ _),layer_sq hπ hg hu ha,layer_sq hπ hg hu hb,scale,
      show e+2=e+1+1 from rfl, pow_succ p.T (e+1),add_mul (e+1) 1,one_mul,← add_assoc,
      pow_add p.z (_+_),Params.q,← pow_mul p.z 2 (m+1+1)]
    ring
  have he := crossing p.q W t P Q (p.z*p.g*a) (p.z*p.g*b) c d hq hs
  have hP : Insertion.P p A u (e+1+2) = P*W :=
    (P_add_two p u (by rw [hπ,one_pow]) hA).trans (mul_assoc _ _ _)
  have hr : r A (e+1+2) = r A (e+1) := by
    have h (i : Fin m) : (e+1+2-A i)%2 = (e+1-A i)%2 := by have := hA i; omega
    simp only [r,h]
  have ht : p.z^(e+1+(e+1)) = t := by
    unfold t Params.q
    rw [← pow_mul,two_mul]
  have hC : Insertion.P p (Fin.cons (e+1) A) (Fin.cons b u) (e+2) =
      Q*t*(p.z*p.g*b) := by
    rw [P_cons,ite_eq_left (by omega),show e+1+(e+2)=e+1+(e+1)+1 by omega,
      pow_succ,ht]
    unfold Q
    ring
  have hD : Insertion.P p (Fin.cons e A) (Fin.cons a u) (e+1+2) =
      P*W*t*(p.z*p.g*a) := by
    rw [P_cons,ite_eq_left (by omega),show e+(e+1+2)=e+1+(e+1)+1 by omega,
      pow_succ,ht,hP]
    ring
  have hp : (raiseParam p).z ≠ 0 := hz
  have hc : (1+r A (e+1)+1)%2=1 ↔ ¬c := by unfold c; omega
  have hd : (1+r A (e+2)+1)%2=1 ↔ ¬d := by unfold d; omega
  have hw : (p.q*W)/p.q = W := mul_div_cancel_left₀ _ hq
  have hw' : p.q^(e+1+2)*(P*W) = (t*P)*(p.q^2*W) := by
    rw [pow_add]
    unfold t
    ring
  have hQ : p.q^(e+2)*Q = t*p.q*Q := by rw [pow_succ _ (e+1)]
  dsimp only
  simp only [step_form p hz,step_form (raiseParam p) hp,scale_raise,
    scale_succ p (m+1),P_raise,hC,hD,hP,hr,show e+1+1=e+2 from rfl,
    show scale p (m+1) = W from rfl,hw,
    show (raiseParam p).q = p.q from rfl,show (raiseParam p).z = p.z from rfl,
    show (raiseParam p).g = p.g from rfl]
  rw [P_cons,P_cons]
  simp only [r_cons,show (e+1-(e+1))%2 ≠ 1 by omega,
    show (e+2-(e+1))%2 = 1 by omega,show (e+2-e)%2 ≠ 1 by omega,
    show (e+1+2-e)%2 = 1 by omega,ite_false,ite_true,mul_one,zero_add,
    show e+(e+2) = e+1+(e+1) by omega,ht,hr,hc,hd,hw',
    show Insertion.P p A u (e+2) = Q from rfl,hQ]
  exact he

end RamifiedSiegelSeries.Local.Trivial

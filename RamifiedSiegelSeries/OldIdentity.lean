module
public import RamifiedSiegelSeries.OldHyper

/-! # Algebra of the asymmetric kernel certificate -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Old

def M (q a x : ℝ) := (x-1)*(a-x/q)+(a-x)*(x*q-1)

def T (q u a x y z : ℝ) :=
  F q u a z * (x/q*((1-x*z)*(y-a*z)/(y-a*x*z/q)) -
    q^2*u*x^2*(y-a*z)/(a*(q^2*u*x-y)) + y*(1-x*z)/(q^2*u*x-y))

private def px (q a x z : ℝ) :=
  a^2*q^2*x*z^2 - a^2*q^2*x*z + a^2*z - a*q*x*z - a*x*z + q*x^2

private def ly (q a y z : ℝ) :=
  a*q^2*y*z^2 - a*q^2*y*z - q*y*z + q + y^2*z - y*z

variable {q u a x y z t p m : ℝ}

private lemma up_combine (hz : z ≠ 0) (hx : q^2*x-1 ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t) :
    (a-x)*(a-x*q)*p - C q a z*(q*x^2/(q^2*x-1))*p =
      q*u*(a*q*x*z-y)*px q a x z/(a*z*(q^2*u*x-y))*t := by
  calc
    _ = -px q a x z / (z*(q^2*x-1)) * ((1-q^2*x*z)*p) := by
      unfold px C
      generalize he : q^2*x-1 = e at hx ⊢
      field_simp
      subst e
      ring
    _ = _ := by
      rw [hp]
      generalize he : q^2*x-1 = e at hx ⊢
      simp only [div_eq_mul_inv, mul_inv]
      field_simp
      ring

private lemma left_combine (hq : q ≠ 0) (hz : z ≠ 0) (hy : y-a*q^2 ≠ 0)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y)*t) :
    -((y-1)*(y/q-1))*m - C q a z*(y/(y-a*q^2))*m =
      -(a*q*x*z-y)*ly q a y z/(q*z*(q^2*u*x-y))*t := by
  calc
    _ = -ly q a y z / (q*z*(y-a*q^2)) * ((y-a*q^2*z)*m) := by
      unfold ly C
      generalize he : y-a*q^2 = e at hy ⊢
      field_simp
      subst e
      ring
    _ = _ := by
      rw [hm]
      generalize he : y-a*q^2 = e at hy ⊢
      simp only [div_eq_mul_inv, mul_inv]
      field_simp

set_option maxHeartbeats 2000000 in
private lemma residue (hq : q ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hg : q^2*u*x-y ≠ 0) (hd : a*x*z-q*y ≠ 0) :
    a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y)) + M q a x - M q a y -
      q*(q*y-a)*(y-a*z)*(u*x-y)/(a*x*z-q*y) + C q a z * (x/q) +
      q*u*(a*q*x*z-y)*px q a x z/(a*z*(q^2*u*x-y)) +
      -(a*q*x*z-y)*ly q a y z/(q*z*(q^2*u*x-y)) = T q u a x y z := by
  unfold T C F M px ly
  rw [show y-a*x*z/q = -(a*x*z-q*y)/q by field_simp; ring]
  generalize he : q^2*u*x-y = e at hg ⊢
  generalize hf : a*x*z-q*y = f at hd ⊢
  field_simp
  subst e f
  ring

lemma local_relation (hq : q ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hx : q^2*x-1 ≠ 0) (hy : y-a*q^2 ≠ 0)
    (hg : q^2*u*x-y ≠ 0) (hd : a*x*z-q*y ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * t) :
    a*(x-q)*(u*x-y)*(x*z-1)/(q*u*(a*x*z-q*y))*t + M q a x*t + (a-x)*(a-x*q)*p -
      ((y-1)*(y/q-1)*m + M q a y*t + q*(q*y-a)*(y-a*z)*(u*x-y)/(a*x*z-q*y)*t) +
      C q a z * (x/q*t - q*x^2/(q^2*x-1)*p - y/(y-a*q^2)*m) = T q u a x y z * t := by
  linear_combination up_combine hz hx hp + left_combine hq hz hy hm +
    t * residue hq hu ha hz hg hd



private lemma next_up (hx : q^2*x-1 ≠ 0) (he : y-a*q*x*z ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t) :
    q*x^2/(q^2*x-1) * ((1-q^2*x*z)*(y-a*z)/(y-a*q*x*z)) * p =
      q^2*u*x^2*(y-a*z)/(a*(q^2*u*x-y))*t := by
  calc
    _ = q*x^2/(q^2*x-1)*((y-a*z)/(y-a*q*x*z))*((1-q^2*x*z)*p) := by ring
    _ = _ := by
      rw [hp]
      generalize hf : q^2*x-1 = f at hx ⊢
      generalize hg : y-a*q*x*z = g at he ⊢
      field_simp

private lemma next_left (hy : y-a*q^2 ≠ 0) (he : y-a*q*x*z ≠ 0)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * t) :
    y/(y-a*q^2) * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * m =
      -(y*(1-x*z)/(q^2*u*x-y))*t := by
  calc
    _ = y/(y-a*q^2)*((1-x*z)/(y-a*q*x*z))*((y-a*q^2*z)*m) := by ring
    _ = _ := by
      rw [hm, show a*q*x*z-y = -(y-a*q*x*z) by ring]
      generalize hf : y-a*q^2 = f at hy ⊢
      generalize hg : y-a*q*x*z = g at he ⊢
      field_simp

set_option maxHeartbeats 400000 in
lemma shifted_relation {c t' p' m' : ℝ} (hq : q ≠ 0)
    (hx : q^2*x-1 ≠ 0) (hy : y-a*q^2 ≠ 0) (he : y-a*q*x*z ≠ 0)
    (hp : (1-q^2*x*z)*p = q*u*(q^2*x-1)*(y-a*q*x*z)/(a*(q^2*u*x-y)) * t)
    (hm : (y-a*q^2*z)*m = (y-a*q^2)*(a*q*x*z-y)/(q^2*u*x-y) * t)
    (ht' : c*t' = F q u a z * ((1-x*z)*(y-a*z)/(y-a*x*z/q)) * t)
    (hp' : c*p' = F q u a z * ((1-q^2*x*z)*(y-a*z)/(y-a*(q^2*x)*z/q)) * p)
    (hm' : c*m' = F q u a z * ((1-x*z)*(y-a*q^2*z)/(y-a*q*x*z)) * m) :
    c*(x/q*t' - q*x^2/(q^2*x-1)*p' - y/(y-a*q^2)*m') = T q u a x y z*t := by
  rw [show a*(q^2*x)*z/q = a*q*x*z by field_simp] at hp'
  rw [mul_sub, mul_sub, mul_left_comm c _ t', mul_left_comm c _ p', mul_left_comm c _ m',
    ht', hp', hm']
  unfold T
  linear_combination -F q u a z * next_up hx he hp - F q u a z * next_left hy he hm

end RamifiedSiegelSeries.Old

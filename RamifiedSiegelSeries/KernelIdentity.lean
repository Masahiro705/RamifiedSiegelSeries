module

public import RamifiedSiegelSeries.KernelShift

/-! # Local algebra of the telescoping certificate
The symmetric summands satisfy a discrete Green identity. The certificate for
the first variable uses just the summand and its upward shift. We split the
rational identity into low-degree steps, separating the shifts from the
symmetry of the residual coefficient.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Kernel

def V (q u a x z : ℝ) := q/z*(x-a*z)*(q^2*u*x*z-1)
def M (q a x : ℝ) := (x-1)*(a-x/q)+(a-x)*(x*q-1)
def residual (q u a x y z : ℝ) :=
  W q a x * R u x z * B q u y x + M q a x + V q u a x z * B q u x y +
    x/q*C q a z - F q u a z*x/q*(R u x z*R u y z-q^2*B q u x y*R u y z)

variable {q u a x y z t p : ℝ}

lemma upper_combine (hq : q ≠ 0) (hz : z ≠ 0) (hx : q^2*x-1 ≠ 0)
    (h : (x-a/q)*(1-q^2*x*z)*p = (q^2*x-1)*(1-q^2*u*x*z)*B q u x y*t) :
    (a-x)*(a-x*q)*p - q*x*C q a z*((x-a/q)/(q^2*x-1))*p =
      V q u a x z * B q u x y * t := by
  unfold C V
  calc
    _ = -q*(x-a*z)/(z*(q^2*x-1)) * ((x-a/q)*(1-q^2*x*z)*p) := by
      generalize hd : q^2*x-1 = d at hx ⊢
      field_simp
      subst d
      ring
    _ = _ := by rw [h]; field_simp; ring

lemma next_combine (hx : q^2*x-1 ≠ 0) (hu : 1-q^2*u*x*z ≠ 0)
    (h : (x-a/q)*(1-q^2*x*z)*p = (q^2*x-1)*(1-q^2*u*x*z)*B q u x y*t) :
    (x-a/q)/(q^2*x-1) * R u (q^2*x) z * p = B q u x y*t := by
  unfold R
  rw [show u*(q^2*x) = q^2*u*x by ring, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero hx hu), h]
  ring

private def splitTerm (q u a x y z : ℝ) :=
  (x-u*y)/q * ((q^2*x+y-(a+1)*q)*(1-y*z)+q^2*z*(x*y-a)*(1-u))/(1-u*y*z)

set_option maxHeartbeats 800000 in
private lemma split_eq (hq : q ≠ 0) (hz : z ≠ 0) (hy : 1-u*y*z ≠ 0)
    (hb : q^2*u*x-y ≠ 0) :
    B q u x y * (V q u a x z + (q*x*F q u a z - W q a y)*R u y z) =
      splitTerm q u a x y z := by
  unfold splitTerm B V F W R
  generalize ha : q^2*u*x-y = d at hb ⊢
  generalize he : 1-u*y*z = e at hy ⊢
  field_simp
  subst d e
  ring

set_option maxHeartbeats 1400000 in
private lemma balance_eq (hq : q ≠ 0) (hz : z ≠ 0) (hx : 1-u*x*z ≠ 0) (hy : 1-u*y*z ≠ 0) :
    splitTerm q u a x y z - splitTerm q u a y x z + M q a x - M q a y +
      (x-y)/q*(C q a z - F q u a z * R u x z * R u y z) = 0 := by
  unfold splitTerm M C F R
  generalize hd : 1-u*x*z = d at hx ⊢
  generalize he : 1-u*y*z = e at hy ⊢
  field_simp
  subst d e
  ring

set_option maxHeartbeats 600000 in
lemma residual_symm (hq : q ≠ 0) (hz : z ≠ 0) (hx : 1-u*x*z ≠ 0) (hy : 1-u*y*z ≠ 0)
    (hb : q^2*u*x-y ≠ 0) (hc : q^2*u*y-x ≠ 0) :
    residual q u a x y z = residual q u a y x z := by
  have h := balance_eq (a := a) hq hz hx hy
  rw [← split_eq hq hz hy hb, ← split_eq hq hz hx hc] at h
  unfold residual
  field_simp at h ⊢
  linear_combination h

end RamifiedSiegelSeries.Kernel

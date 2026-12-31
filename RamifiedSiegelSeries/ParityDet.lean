module

public import RamifiedSiegelSeries.Heisenberg
public import Mathlib.LinearAlgebra.Determinant

/-!
# Fixing the scalar of a finite Weil intertwiner

For a parity-preserving operator, take the determinant on even functions
divided by the determinant on odd functions. Both determinants can be
computed on the original space by acting as the identity on the opposite
parity. For a diagonal operator, each nonzero pair cancels, leaving the
single value at the origin. This proves in particular that a scalar acts
on the determinant ratio as itself.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module
open scoped Classical

variable {X : Type*} [AddCommGroup X]
variable {T S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)}

/-- Commutation with the involution on the Schrödinger model. -/
def ParityStable (T : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) : Prop :=
  ∀ (f : X → ℂ) (x : X), T (fun y => f (-y)) x = T f (-x)

theorem ParityStable.mul (ht : ParityStable T) (hs : ParityStable S) :
    ParityStable (T * S) := by
  intro f x
  change T (S _) x = T (S f) (-x)
  rw [show S (fun y => f (-y)) = fun y => S f (-y) from funext (hs f),ht]

theorem ParityStable.inv (ht : ParityStable T) : ParityStable T⁻¹ := by
  intro f x
  suffices T⁻¹ (fun y => f (-y)) = fun y => T⁻¹ f (-y) from congrFun this x
  apply T.injective
  funext y
  rw [ht]
  simp

/-- Act by T on functions of parity e, by the identity otherwise. -/
def parityPart (e : ℂ) (T : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) : Module.End ℂ (X → ℂ) where
  toFun f := (2 : ℂ)⁻¹ • (T f + e • (fun y => T f (-y)) + f - e • (fun y => f (-y)))
  map_add' f g := by
    funext x
    simp
    ring
  map_smul' c f := by
    funext x
    simp
    ring

theorem parityPart_mul (e : ℂ) (he : e^2 = 1) (ht : ParityStable T) :
    parityPart e (T * S) = parityPart e T * parityPart e S := by
  apply LinearMap.ext
  intro f
  funext x
  simp only [parityPart, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp,
    map_smul, map_sub, map_add, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Pi.add_apply, ht (S f) x, ht f x, ht (S f) (-x), ht f (-x), neg_neg]
  ring_nf
  rw [he]
  ring

@[simp] theorem parityPart_one (e : ℂ) :
    parityPart e (1 : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  simp [parityPart]
  ring

theorem parityPart_det_ne_zero (e : ℂ) (he : e^2 = 1) (ht : ParityStable T) :
    LinearMap.det (parityPart e T) ≠ 0 := by
  have h : parityPart e T * parityPart e T⁻¹ = 1 := by
    rw [← parityPart_mul e he ht, mul_inv_cancel, parityPart_one]
  have h' := congrArg LinearMap.det h
  rw [map_mul,map_one] at h'
  exact left_ne_zero_of_mul_eq_one h'

/-- The determinant on even functions divided by the determinant on odd functions. -/
def parityDet (T : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) : ℂ :=
  LinearMap.det (parityPart 1 T) / LinearMap.det (parityPart (-1) T)

theorem parityDet_ne_zero (ht : ParityStable T) : parityDet T ≠ 0 :=
  div_ne_zero (parityPart_det_ne_zero 1 (by norm_num) ht)
    (parityPart_det_ne_zero (-1) (by norm_num) ht)

theorem parityDet_mul (ht : ParityStable T) (_hs : ParityStable S) :
    parityDet (T * S) = parityDet T * parityDet S := by
  unfold parityDet
  rw [parityPart_mul 1 (by norm_num) ht, parityPart_mul (-1) (by norm_num) ht,
    map_mul, map_mul, div_mul_div_comm]

variable [Fintype X]

private def pointMul (d : X → ℂ) : Module.End ℂ (X → ℂ) where
  toFun f x := d x * f x
  map_add' f g := by funext x; simp [mul_add]
  map_smul' c f := by funext x; simp [mul_left_comm]

omit [AddCommGroup X] in
private theorem pointMul_det (d : X → ℂ) :
    LinearMap.det (pointMul d) = ∏ x, d x := by
  have he : LinearMap.toMatrix' (pointMul d) = Matrix.diagonal d := by
    ext i j
    simp [LinearMap.toMatrix'_apply, pointMul, Matrix.diagonal_apply, Pi.single_apply]
  rw [← LinearMap.det_toMatrix', he, Matrix.det_diagonal]

/-- Every pair {x,−x} off the origin contributes the same factor on both sides. -/
theorem parityDet_diag (hX : ∀ x : X, -x = x → x = 0) {T : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)}
    (ht : ParityStable T) (d : X → ℂ) (hd : ∀ f x, T f x = d x * f x) :
    parityDet T = d 0 := by
  let j := Fintype.equivFin X
  let m : X → ℂ := fun x => if j x < j (-x) then 1 else -1
  have hm (x : X) (hx : x ≠ 0) : m (-x) = -m x := by
    have hn : j (-x) ≠ j x := fun h => hx (hX _ (j.injective h))
    rcases lt_or_gt_of_ne hn with h | h <;> simp [m,h,not_lt_of_ge h.le]
  have hm' : LinearMap.det (pointMul m) ≠ 0 := by
    rw [pointMul_det]
    refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
    unfold m
    split <;> simp
  let r : X → ℂ := fun x => if x = 0 then d 0 else 1
  have hr : LinearMap.det (pointMul r) = d 0 := by
    rw [pointMul_det]
    simp [r]
  have he : parityPart 1 T * pointMul m = pointMul m * pointMul r * parityPart (-1) T := by
    apply LinearMap.ext
    intro f
    funext x
    by_cases hx : x = 0
    · simp [parityPart, pointMul, r, hx, hd]
      ring
    simp [parityPart, pointMul, r, hx, hd, hm x hx]
    ring
  have h' : LinearMap.det (parityPart 1 T) * LinearMap.det (pointMul m) =
      d 0 * LinearMap.det (parityPart (-1) T) * LinearMap.det (pointMul m) := by
    have h' := congrArg LinearMap.det he
    simp only [map_mul,hr] at h'
    rw [h']
    ring
  exact (div_eq_iff (parityPart_det_ne_zero (-1) (by norm_num) ht)).mpr
    (mul_right_cancel₀ hm' h')

end RamifiedSiegelSeries.FiniteFourier

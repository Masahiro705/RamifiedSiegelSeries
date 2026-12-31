module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic

/-!
# A rational limit from a finite matrix recurrence

Only one observed coordinate needs to converge. Clear the common
denominator d and remove all factors T − d from the characteristic
polynomial. Cayley–Hamilton then annihilates the resulting sequence
by a finite difference. A convergent sequence with this property is
constant. All arguments are pointwise, including at specializations
where the multiplicity of d increases.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial Matrix Filter
open scoped Topology

namespace MatrixLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {B : Matrix ι ι ℂ[X]} {d : ℂ[X]} {z : ℂ} {i : ι} {v : ℂ}

def observe (A : Matrix ι ι ℂ) (z : ℂ) (i : ι) (w : ι → ℂ[X]) (k : ℕ) : ℂ :=
  (A ^ k *ᵥ (eval z ∘ w)) i

theorem observe_add (w u : ι → ℂ[X]) (k : ℕ) :
    observe A z i (w + u) k = observe A z i w k + observe A z i u k := by
  have he : eval z ∘ (w + u) = (eval z ∘ w) + (eval z ∘ u) :=
    funext fun _ => eval_add
  rw [observe, he, mulVec_add]
  rfl

theorem observe_smul (c : ℂ[X]) (w : ι → ℂ[X]) (k : ℕ) :
    observe A z i (c • w) k = c.eval z * observe A z i w k := by
  have he : eval z ∘ (c • w) = c.eval z • (eval z ∘ w) :=
    funext fun _ => eval_mul
  rw [observe, he, mulVec_smul]
  rfl

theorem observe_shift (hB : d.eval z • A = B.map (eval z)) (w : ι → ℂ[X]) (k : ℕ) :
    observe A z i (B *ᵥ w) k = d.eval z * observe A z i w (k+1) := by
  have he : eval z ∘ (B *ᵥ w) = B.map (eval z) *ᵥ (eval z ∘ w) :=
    funext fun j => (evalRingHom z).map_mulVec B w j
  rw [observe, he, ← hB, smul_mulVec, mulVec_smul, mulVec_mulVec, ← pow_succ]
  rfl

theorem observe_difference (hB : d.eval z • A = B.map (eval z)) (w : ι → ℂ[X]) (k : ℕ) :
    observe A z i ((B - algebraMap ℂ[X] (Matrix ι ι ℂ[X]) d) *ᵥ w) k =
      d.eval z * (observe A z i w (k+1) - observe A z i w k) := by
  have he (u u' : ι → ℂ[X]) : observe A z i (u-u') k = observe A z i u k - observe A z i u' k := by
    have hm : eval z ∘ (u-u') = (eval z ∘ u) - (eval z ∘ u') := funext fun _ => eval_sub _ _ _
    rw [observe, hm, mulVec_sub]
    rfl
  rw [sub_mulVec, he, observe_shift hB, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
    observe_smul, mul_sub]

theorem observe_aeval (hB : d.eval z • A = B.map (eval z)) (w : ι → ℂ[X])
    (hv : Tendsto (observe A z i w) atTop (𝓝 v)) (Q : Polynomial ℂ[X]) :
    Tendsto (observe A z i (aeval B Q *ᵥ w)) atTop (𝓝 ((Q.eval d).eval z * v)) := by
  induction Q using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, eval_C]
    exact (hv.const_mul _).congr (fun k => (observe_smul _ _ k).symm)
  | add p q hp hq =>
    rw [map_add, add_mulVec, eval_add, eval_add, add_mul]
    exact (hp.add hq).congr (fun k => (observe_add _ _ k).symm)
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, map_mul, aeval_X, ← mulVec_mulVec, eval_mul, eval_X,
      eval_mul, mul_assoc]
    exact ((ih.comp (tendsto_add_atTop_nat 1)).const_mul _).congr
      (fun k => (observe_shift hB _ k).symm)

theorem observe_constant (hd : d.eval z ≠ 0) (hB : d.eval z • A = B.map (eval z))
    (r : ℕ) (w : ι → ℂ[X]) (hv : Tendsto (observe A z i w) atTop (𝓝 v))
    (hw : (B - algebraMap ℂ[X] (Matrix ι ι ℂ[X]) d) ^ r *ᵥ w = 0) :
    ∀ k, observe A z i w k = v := by
  induction r generalizing w v with
  | zero =>
    rw [pow_zero, one_mulVec] at hw
    subst w
    have he : observe A z i 0 = fun _ => 0 := by
      funext k
      have hz : eval z ∘ (0 : ι → ℂ[X]) = 0 := funext fun _ => eval_zero
      rw [observe, hz, mulVec_zero]
      rfl
    rw [he] at hv ⊢
    exact fun _ => tendsto_nhds_unique tendsto_const_nhds hv
  | succ r ih =>
    rw [pow_succ, ← mulVec_mulVec] at hw
    have hh := ((hv.comp (tendsto_add_atTop_nat 1)).sub hv).const_mul (d.eval z)
    rw [sub_self, mul_zero] at hh
    have h := ih _ (hh.congr (fun k => (observe_difference hB _ k).symm)) hw
    have hs (k : ℕ) : observe A z i w (k+1) = observe A z i w k := by
      have ht := h k
      rw [observe_difference hB] at ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hd)
    have hc : observe A z i w = fun _ => observe A z i w 0 := by
      funext k
      induction k with
      | zero => rfl
      | succ k hk => exact (hs k).trans hk
    have ht := tendsto_nhds_unique (tendsto_const_nhds.congr (congrFun hc.symm)) hv
    exact fun k => (congrFun hc k).trans ht

end MatrixLimit

open MatrixLimit

/-- A single residual characteristic polynomial evaluates every convergent
coordinate, for every starting vector, even if other coordinates diverge. -/
theorem matrix_limit_formula {σ ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set σ}
    (z : σ → ℂ) (A : σ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ[X]) (d : ℂ[X])
    (Q : Polynomial ℂ[X]) (r : ℕ) (hQ : B.charpoly = (X - C d)^r * Q)
    (b : ι → ℂ) (i : ι) (v : σ → ℂ)
    (hd : ∀ s ∈ S, d.eval (z s) ≠ 0)
    (hB : ∀ s ∈ S, d.eval (z s) • A s = B.map (eval (z s)))
    (hv : ∀ s ∈ S, Tendsto (fun k : ℕ => ((A s)^k *ᵥ b) i) atTop (𝓝 (v s))) :
    ∀ s ∈ S, (Q.eval d).eval (z s) * v s =
      ((aeval B Q *ᵥ (fun j => C (b j))) i).eval (z s) := by
  let w : ι → ℂ[X] := fun j => C (b j)
  intro s hs
  have hlim : Tendsto (observe (A s) (z s) i w) atTop (𝓝 (v s)) := by
    have he : eval (z s) ∘ w = b := funext fun _ => eval_C
    unfold observe
    rw [he]
    exact hv s hs
  have H := B.aeval_self_charpoly
  rw [hQ, map_mul, map_pow, map_sub, aeval_X, aeval_C] at H
  have he := observe_constant (hd s hs) (hB s hs) _
    _ (observe_aeval (hB s hs) w hlim Q) (by rw [mulVec_mulVec, H, zero_mulVec]) 0
  rw [observe, pow_zero, one_mulVec] at he
  exact he.symm

end RamifiedSiegelSeries.Local

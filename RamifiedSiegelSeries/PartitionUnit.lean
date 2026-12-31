module

public import RamifiedSiegelSeries.MergeSum
public import RamifiedSiegelSeries.UnitProduct
public import RamifiedSiegelSeries.TailMass
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The unit initial value from the full partition sum

If every valuation is zero, each positive depth equals one. Thus the
number of selected indices in the merge formula is exactly the codimension
of the nonnegative tail. Its complementary capped sum is the total tail mass.
The linear factors indexed by consecutive even and odd positions have
opposite coefficients, so their product recovers the unit generating function.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset Polynomial Peak Cancellation
open scoped Classical ComplexOrder

variable {n : ℕ} {p : Params}

namespace PartitionUnit

private theorem unit_domain (t : ℕ) :
    domain (0 : Fin n → ℕ) t = merge (0 : Fin n → ℕ) t 0 n (n-t) := by
  ext c
  rw [mem_domain,mem_merge]
  refine ⟨fun hc => ⟨hc,?_,?_⟩,fun h => h.1⟩
  · intro i
    have hb : c.x t i ≤ 1 := hc.bound i
    exact or_iff_not_imp_left.mpr fun hn => ⟨by omega,i.isLt⟩
  · have hs : (∑ i, if c.x t i = 1 then 1 else 0) + t = n := by
      calc
        _ = (∑ i, if c.x t i = 1 then 1 else 0) +
            (∑ i, if c.b i < t then 1 else 0) := congrArg _ hc.tail.symm
        _ = ∑ _i : Fin n, (1 : ℕ) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          have hb : c.x t i ≤ 1 := hc.bound i
          unfold Config.x at *
          split_ifs <;> omega
        _ = n := by simp
    change (∑ i, if c.x t i = 1 then 1 else 0) = n - t
    omega

private theorem unit_coeff (t : Fin (n+1)) (v : ℕ → ℂ)
    (ht : series p (fun _ : Fin t.val => 0) (fun _ => 0) t.val = 1) :
    series p (0 : Fin n → ℕ) (fun i => v i.val) t.val =
    p.T^(n-t.val) * (run (factor p 0 v 0 0) n).coeff (n-t.val) := by
  have hc : capped p 0 v t.val t.val 0 = 1 := by
    change series p (0 : Fin t.val → ℕ) 0 t.val = 1 at ht
    rw [series,unit_domain (n := t.val),Nat.sub_self] at ht
    rw [← base_merge (m := t.val) (b := 0) (j := t.val) (e := 0)
      (a := 0) (v := v) (A := 0) (u := 0) p
      (fun _ _ => rfl) (fun _ _ _ => rfl) (by intro i hi; omega)]
    exact ht
  have hr : n = t.val + (n-t.val) := by omega
  have hm := merge_formula (a := 0) (v := v) (j := n) (b := 0) (e := 0) (t := t.val)
    p (0 : Fin n → ℕ) (fun i => v i.val) hr (by omega)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) (by intro i hi; omega)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => ⟨rfl,rfl⟩)
  rw [series,unit_domain]
  have hf (i : ℕ) : factor p 0 v 0 t.val i = factor p 0 v 0 0 i := by simp [factor]
  simpa only [hc,hf,correction,pow_zero,one_pow,one_mul,mul_one,Nat.zero_add,pow_one] using hm

private theorem sign_factor (hz : p.z ≠ 0) (v : ℕ → ℂ) (i : ℕ) :
    factor p 0 v 0 0 i =
      if i % 2 = 1 then -((p.z*p.g)^i * (∏ a ∈ range i, v a) * p.pi)
      else (p.z*p.g)^(i+1) * (∏ a ∈ range (i+1), v a) * p.pi := by
  have ha (a : ℕ) : atom p 0 v 0 a = (p.z * p.g) * v a := by
    simp [atom,Params.q]
    field_simp
  have hh : count 0 0 i = i := by simp [count]
  simp only [factor,ha,hh,prod_mul_distrib,prod_const,card_range,V,L,pow_zero,
    mul_one,Nat.zero_add,pow_one,Params.q]
  split
  · field_simp
    ring
  · rw [prod_range_succ,pow_succ]
    field_simp
    ring

private theorem run_product (hz : p.z ≠ 0) (v : ℕ → ℂ) (Y : ℂ) (n : ℕ)
    (hu : ∀ i < n, v i ^ 2 = 1) :
    (run (factor p 0 v 0 0) n).eval (p.T * Y) =
    (∏ j ∈ range (n/2), (1 - ((p.z*p.g)^(2*j+1) * (p.pi*p.T*Y))^2)) *
      if n%2 = 1 then 1 + (p.z*p.g)^n * (∏ i ∈ range n, v i) * (p.pi*p.T*Y) else 1 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    let g := factor p 0 v 0 0
    rw [show run g (n+1) = run g n * lin (g n) from prod_range_succ _ _,
      eval_mul, ih (fun i hi => hu i (by omega)),lin,eval_add,eval_one,eval_mul,eval_C,eval_X]
    unfold g
    rw [sign_factor hz v n]
    by_cases h : n % 2 = 1
    · have hs : (∏ i ∈ range n, v i)^2 = 1 := by
        rw [← prod_pow]
        exact prod_eq_one fun i hi => hu i (Nat.lt_succ_of_lt (mem_range.mp hi))
      simp only [ite_eq_left h,ite_eq_right (show ¬(n+1)%2 = 1 by omega),
        show (n+1)/2 = n/2+1 by omega,prod_range_succ,show 2*(n/2)+1 = n by omega,mul_one]
      generalize (∏ j ∈ range (n/2), (1 - ((p.z*p.g)^(2*j+1) * (p.pi*p.T*Y))^2)) = b
      linear_combination -b * ((p.z*p.g)^n * (p.pi*p.T*Y))^2 * hs
    · simp only [ite_eq_right h,ite_eq_left (show (n+1)%2 = 1 by omega),
        show (n+1)/2 = n/2 by omega,mul_one]
      ring

private theorem run_degree (g : ℕ → ℂ) (n : ℕ) : (run g n).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  refine (natDegree_prod_le (range n) (fun i => lin (g i))).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, 1 := by
      apply sum_le_sum
      intro i _
      apply (natDegree_add_le _ _).trans
      refine max_le (by simp) ?_
      exact (natDegree_mul_le).trans (by simp)
    _ = n := by simp

end PartitionUnit

open PartitionUnit

/-- At zero valuation the generating function is the product of one factor
for each pair and, in odd dimension, a final linear factor. -/
theorem series_unit (hq : 1 < p.q) (u : Fin n → ℂ) (hu : ∀ i, u i ^ 2 = 1) (Y : ℂ) :
    (∑ t : Fin (n+1), Y^(n-t.val) * series p 0 u t.val) = Local.unitProduct p u Y := by
  have hz : p.z ≠ 0 := fun h => (zero_lt_one.trans hq).ne' (by simp [Params.q,h])
  let v (i : ℕ) := if hi : i < n then u ⟨i,hi⟩ else 0
  have hv (i : Fin n) : v i.val = u i := by simp [v,i.isLt]
  have hs (i : ℕ) (hi : i < n) : v i ^ 2 = 1 := by simpa [v,hi] using hu ⟨i,hi⟩
  let g := factor p 0 v 0 0
  have hr : (run g n).eval (p.T * Y) = Local.unitProduct p u Y := by
    rw [run_product hz v Y n hs,Local.unitProduct,← Fin.prod_univ_eq_prod_range v]
    simp_rw [hv]
  rw [← hr,eval_eq_sum_range' (run_degree g n),← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => (run g n).coeff i.val * (p.T * Y)^i.val)]
  apply sum_congr rfl
  intro t _
  have hc := unit_coeff t v (tail_mass p hq t.val)
  simp_rw [hv] at hc
  have he : (Fin.revPerm t).val = n - t.val := by
    change t.rev.val = _
    rw [Fin.val_rev]
    omega
  rw [hc,he,mul_pow]
  dsimp [g]
  ring

end RamifiedSiegelSeries.Insertion

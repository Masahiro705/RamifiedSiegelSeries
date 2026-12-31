module

public import RamifiedSiegelSeries.Shift
public import RamifiedSiegelSeries.Balance
public import RamifiedSiegelSeries.Product
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Endpoints and the spectral shift

Every operator commuting with L acts by a scalar on each of its eigenlines.
Since the columns are normalized at N, the scalar is exactly the value in
the last row. To evaluate that row we transport the shift of the opposite
endpoint along each line and interpolate on the infinite grid q^(2m).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Polynomial

def spectralPoly (q : ℝ) (N j : ℕ) : ℝ[X] :=
  ∏ k ∈ range N, (if k < N-j then C (q^(2*k+1))*X - 1 else C (q^(2*k+1))-X) *
    C (q^(2*k+1)-1)⁻¹

@[simp] theorem spectralPoly_eval (q u : ℝ) (N j : ℕ) :
    eval u (spectralPoly q N j) = spectral q u N j := by
  unfold spectralPoly spectral
  rw [eval_prod]
  refine prod_congr rfl fun k _ => ?_
  split <;> simp [div_eq_mul_inv]

/-- The first row fixes the last-row value of a commuting operator.
Both endpoints are used here. The nonvanishing needed for cancellation
is a consequence of the difference equation. -/
theorem endpoint_transfer {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2*N)
    (A : Module.End ℝ (Vec N)) (ha : Commute (L q N) A) :
    A (evenCol q N j) (Fin.last N) * evenCol q N j 0 = A (evenCol q N j) 0 :=
  (congrFun (diagonal_of_commute hq A ha hj) 0).symm

private theorem edge_pair_one (q : ℝ) (N : ℕ) (v : Vec N) :
    pairing q N (cut N (edge q 1 N)) v = v 0 := by
  rw [pairing_apply, sum_eq_single 0]
  · simp [cut, edge_one]
  · intro i _ hi
    have h : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [cut, edge_one, h]
  · simp

/-- Translation of the first row against an eigenvector. -/
theorem edge_pair_shift {q : ℝ} (hq : 1 < q) (u : ℝ) {N j : ℕ} (hj : j ≤ 2*N) :
    (1-q*u)*(1-q*u/q^(2*N)) * pairing q N (cut N (edge q (q^2*u) N)) (evenCol q N j) =
      ((1-q*u)^2-q*u/q^(2*N)*(q^(2*N-j)-q^j)^2) *
        pairing q N (cut N (edge q u N)) (evenCol q N j) := by
  have h := congrArg (fun v => pairing q N v (evenCol q N j)) (edge_shift hq u N)
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    pairing_L hq, L_evenCol hq hj] at h
  rw [h]
  ring

private theorem no_grid_pole {q : ℝ} (hq : 1 < q) (N m : ℕ) :
    (1-q*grid q m)*(1-q*grid q m/q^(2*N)) ≠ 0 := by
  unfold grid
  rw [← pow_mul]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
  · rw [← pow_succ']
    exact (one_lt_pow₀ hq (Nat.succ_ne_zero _)).ne
  · intro he
    exact odd_gap hq N m (by
      have hh := (div_eq_iff (pow_ne_zero (2*N) (zero_lt_one.trans hq).ne')).mp he.symm
      simpa using hh.symm)

/-- Last-row evaluation for any polynomial family with the indicated
commutation and first-row identities. Only these two inputs depend on
the particular hypergeometric kernel. -/
theorem endpoint_evaluation {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ N)
    (A : ℝ → Module.End ℝ (Vec N))
    (hc : ∀ u, Commute (L q N) (A u))
    (hf : ∀ u v, A u v 0 = pairing q N (cut N (edge q u N)) v)
    (p : ℝ[X]) (hp : ∀ u, eval u p = A u (evenCol q N j) (Fin.last N)) :
    p = spectralPoly q N j := by
  have hj' : j ≤ 2*N := by omega
  have eq (u : ℝ) : eval u p * evenCol q N j 0 =
      pairing q N (cut N (edge q u N)) (evenCol q N j) := by
    rw [hp, endpoint_transfer hq hj' _ (hc u), hf]
  have shift (u : ℝ) :
      (1-q*u)*(1-q*u/q^(2*N)) * eval (q^2*u) p =
        ((1-q*u)^2-q*u/q^(2*N)*(q^(2*N-j)-q^j)^2) * eval u p := by
    apply mul_right_cancel₀ (evenCol_zero_ne hq hj')
    rw [mul_assoc, eq, mul_assoc _ (eval u p), eq, edge_pair_shift hq u hj']
  apply eq_of_infinite_eval_eq
  have hinj : Function.Injective (grid q) :=
    (pow_right_strictMono₀ (one_lt_pow₀ hq (by decide : 2 ≠ 0))).injective
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  change eval (grid q m) p = eval (grid q m) (spectralPoly q N j)
  rw [spectralPoly_eval]
  induction m with
  | zero =>
    rw [show grid q 0 = 1 by simp [grid], spectral_one hq]
    apply mul_right_cancel₀ (evenCol_zero_ne hq hj')
    rw [eq, one_mul, edge_pair_one]
  | succ m ih =>
    rw [show grid q (m+1) = q^2 * grid q m by simp only [grid, pow_succ']]
    apply mul_left_cancel₀ (no_grid_pole hq N m)
    rw [shift, spectral_shift hq _ hj, ih]

end RamifiedSiegelSeries

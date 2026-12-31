module

public import RamifiedSiegelSeries.Endpoint
public import RamifiedSiegelSeries.Continuation
public import RamifiedSiegelSeries.Kernel

/-!
# From the two-variable kernel to the operator

All arguments in this file are polynomial in the spectral parameter.
The reversible weight changes the identity on the two variables of the
symmetric kernel into ordinary commutation of operators on column vectors.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Polynomial Finset

/-- The polynomial entries, before the common meromorphic scalar and the diagonal gauge. -/
def entry (q : ℝ) (N i k : ℕ) : ℝ[X] := C (weight q N k) * kernelPoly q N i k

/-- The polynomial whose value is the action of row i on the j-th column. -/
def rowValue (q : ℝ) (N i j : ℕ) : ℝ[X] :=
  ∑ k : Fin (N+1), entry q N i k * C (evenCol q N j k)

def kernelRow (q u : ℝ) (N i : ℕ) : Vec N :=
  cut N fun k => eval u (kernelPoly q N i k)

/-- Even block of the intertwiner with its common scalar and gauge removed. -/
def A (q u : ℝ) (N : ℕ) : Module.End ℝ (Vec N) :=
  LinearMap.pi fun i => pairing q N (kernelRow q u N i)

theorem A_apply (q u : ℝ) (N : ℕ) (v : Vec N) (i : Fin (N+1)) :
    A q u N v i = ∑ k : Fin (N+1), eval u (entry q N i k) * v k := by
  simp only [A, LinearMap.pi_apply, pairing_apply, kernelRow, cut, entry, eval_mul, eval_C]

theorem A_hypergeometric {q u : ℝ} (hq : 1 < q) (hu : Generic q u) (N : ℕ)
    (v : Vec N) (i : Fin (N+1)) :
    A q u N v i = ∑ k : Fin (N+1), weight q N k * G q u N i k * v k := by
  simp only [A_apply, entry, eval_mul, eval_C, kernelPoly_eval hq hu]

theorem rowValue_eval (q u : ℝ) (N : ℕ) (i : Fin (N+1)) (j : ℕ) :
    eval u (rowValue q N i j) = A q u N (evenCol q N j) i := by
  simp only [rowValue, eval_finsetSum, eval_mul, eval_C, A_apply]

theorem A_first {q : ℝ} (hq : 1 < q) (N : ℕ) (u : ℝ) (v : Vec N) :
    A q u N v 0 = pairing q N (cut N (edge q u N)) v := by
  have he : kernelRow q u N 0 = cut N (edge q u N) := by
    funext k
    change eval u (kernelPoly q N 0 k) = edge q u N k
    rw [kernelPoly_symm hq, kernelPoly_zero_col hq]
    rfl
  change pairing q N (kernelRow q u N 0) v = _
  rw [he]

/-- Continuation of the two-variable identity even at the singular parameters. -/
theorem kernel_relation_poly {q : ℝ} (hq : 1 < q) {N : ℕ}
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    C (lower q i) * kernelPoly q N (i-1) j + C (middle q N i) * kernelPoly q N i j +
      C (upper q N i) * kernelPoly q N (i+1) j =
    C (lower q j) * kernelPoly q N i (j-1) + C (middle q N j) * kernelPoly q N i j +
      C (upper q N j) * kernelPoly q N i (j+1) := by
  apply eq_of_generic hq
  intro u hu
  simp only [eval_add, eval_mul, eval_C, kernelPoly_eval hq hu]
  exact G_comm hq hu hi hj

theorem kernelRow_L {q : ℝ} (hq : 1 < q) {N : ℕ}
    (u : ℝ) (i : Fin (N+1)) :
    lower q i • kernelRow q u N (i.val-1) + middle q N i • kernelRow q u N i +
      upper q N i • kernelRow q u N (i.val+1) = L q N (kernelRow q u N i) := by
  funext j
  have e := congrArg (eval u) (kernel_relation_poly hq
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))
  simp only [eval_add, eval_mul, eval_C] at e
  simp only [kernelRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, L_apply hq]
  exact e

theorem L_commute_A {q : ℝ} (hq : 1 < q) {N : ℕ}
    (u : ℝ) : Commute (L q N) (A q u N) := by
  apply LinearMap.ext
  intro v
  funext i
  change L q N (cut N (fun k => pairing q N (kernelRow q u N k) v)) i =
    pairing q N (kernelRow q u N i) (L q N v)
  rw [L_apply hq, ← pairing_L hq, ← kernelRow_L hq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

theorem last_row {q : ℝ} (hq : 1 < q) {N : ℕ}
    {j : ℕ} (hj : j ≤ N) : rowValue q N N j = spectralPoly q N j :=
  endpoint_evaluation hq hj (fun u => A q u N) (L_commute_A hq) (A_first hq N)
    _ (fun u => rowValue_eval q u N (Fin.last N) j)

/-- The identity in the polynomial ring, including all columns by reflection. -/
theorem diagonal_polynomial {q : ℝ} (hq : 1 < q) {N : ℕ}
    (i : Fin (N+1)) {j : ℕ} (hj : j ≤ 2*N) :
    rowValue q N i j = spectralPoly q N (min j (2*N-j)) * C (evenCol q N j i) := by
  have ht : min j (2*N-j) ≤ N := by omega
  have he : evenCol q N (min j (2*N-j)) = evenCol q N j := by
    rcases le_total j (2*N-j) with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', evenCol_reflect hq hj]
  apply eq_of_generic hq
  intro u _
  rw [eval_mul, eval_C, ← last_row hq ht, rowValue_eval,
    show eval u (rowValue q N N (min j (2*N-j))) = _ from
      rowValue_eval q u N (Fin.last N) (min j (2*N-j)), he]
  exact congrFun (diagonal_of_commute hq _ (L_commute_A hq u) hj) i

end RamifiedSiegelSeries

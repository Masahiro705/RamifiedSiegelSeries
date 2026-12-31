module

public import RamifiedSiegelSeries.Krawtchouk
public import RamifiedSiegelSeries.Coeff
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The full and even q-Krawtchouk spectra

The two boundary coefficients vanish. We can therefore evaluate each operator on
an arbitrary extension of a finite vector to the natural numbers. This lets us
compute the two steps of the walk before restricting to even rows.

A nonzero lower diagonal makes the last coordinate a normalization for *any*
eigenvalue of the even operator. The zero eigenvalue in the middle causes no
exception, since the downward recursion never divides by the eigenvalue.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

/-- Rows numbered from zero through `n`. -/
abbrev Vec (n : ℕ) := Fin (n + 1) → ℝ

/-- Restrict a sequence to the rows of a finite vector. -/
def cut (n : ℕ) (f : ℕ → ℝ) : Vec n := fun i => f i

def coord (n k : ℕ) : Vec n →ₗ[ℝ] ℝ :=
  LinearMap.proj (⟨min k n, by omega⟩ : Fin (n + 1))

theorem exists_cut {n : ℕ} (v : Vec n) : ∃ f : ℕ → ℝ, cut n f = v := by
  refine ⟨fun i => coord n i v, ?_⟩
  funext i
  change v ⟨min i.val n, _⟩ = v i
  exact congrArg v (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

/-- The tridiagonal q-Krawtchouk operator. -/
def T (q : ℝ) (n : ℕ) : Module.End ℝ (Vec n) :=
  LinearMap.pi fun i : Fin (n + 1) =>
    (q ^ i.val - 1) • coord n (i.val - 1) + (q ^ n - q ^ i.val) • coord n (i.val + 1)

private def step (q : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (q ^ i - 1) * f (i - 1) + (q ^ n - q ^ i) * f (i + 1)

private theorem T_cut (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    T q n (cut n f) = cut n (step q n f) := by
  funext i
  change (q ^ i.val - 1) * f (min (i.val - 1) n) +
    (q ^ n - q ^ i.val) * f (min (i.val + 1) n) = step q n f i
  unfold step
  rw [min_eq_left (show i.val - 1 ≤ n by omega)]
  by_cases hi : i.val = n
  · simp [hi]
  · rw [min_eq_left (show i.val + 1 ≤ n by omega)]

theorem T_apply (q : ℝ) {n : ℕ} (f : ℕ → ℝ) (i : Fin (n + 1)) :
    T q n (cut n f) i =
      (q ^ i.val - 1) * f (i.val - 1) + (q ^ n - q ^ i.val) * f (i.val + 1) := by
  rw [T_cut]
  rfl

/-- The even block of the square, with the original rows `2*i` now numbered `i`. -/
def L (q : ℝ) (N : ℕ) : Module.End ℝ (Vec N) :=
  LinearMap.pi fun i : Fin (N + 1) =>
    lower q i • coord N (i.val - 1) + middle q N i • coord N i.val +
    upper q N i • coord N (i.val + 1)

theorem L_apply {q : ℝ} (_hq : 1 < q) {N : ℕ} (f : ℕ → ℝ) (i : Fin (N + 1)) :
    L q N (cut N f) i =
      lower q i * f (i.val - 1) + middle q N i * f i + upper q N i * f (i.val + 1) := by
  change lower q i * f (min (i.val - 1) N) + middle q N i * f (min i.val N) +
    upper q N i * f (min (i.val + 1) N) = _
  rw [min_eq_left (show i.val - 1 ≤ N by omega), min_eq_left (Nat.le_of_lt_succ i.isLt)]
  by_cases hi : i.val = N
  · simp [upper, hi]
  · rw [min_eq_left (show i.val + 1 ≤ N by omega)]

def evenPart (N : ℕ) (v : Vec (2 * N)) : Vec N :=
  fun i => v ⟨2 * i.val, by omega⟩

private theorem step_twice {q : ℝ} (hq : 1 < q) (N : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    step q (2 * N) (step q (2 * N) f) (2 * i) =
    lower q i * f (2 * (i - 1)) + middle q N i * f (2 * i) +
    upper q N i * f (2 * (i + 1)) := by
  unfold step lower middle upper
  by_cases hi : i = 0
  · subst i
    simp
    ring
  have hpow : q ^ (2 * i - 1) = q ^ (2 * i) / q := by
    rw [eq_div_iff (show q ≠ 0 from ne_of_gt (lt_trans zero_lt_one hq)),
      ← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 * i by omega)]
  rw [hpow, pow_succ, show 2 * i - 1 - 1 = 2 * (i - 1) by omega,
    show 2 * i - 1 + 1 = 2 * i by omega, show 2 * i + 1 - 1 = 2 * i by omega,
    show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
  ring

/-- Restriction to even coordinates intertwines `T²` with `L`. -/
theorem L_square {q : ℝ} (hq : 1 < q) (N : ℕ) (v : Vec (2 * N)) :
    L q N (evenPart N v) = evenPart N ((T q (2 * N) ^ 2) v) := by
  obtain ⟨f, rfl⟩ := exists_cut v
  rw [sq, mul_apply_eq_comp, T_cut, T_cut]
  funext i
  change L q N (cut N (fun k => f (2 * k))) i = _
  rw [L_apply hq]
  exact (step_twice hq N f i).symm

/-- A column of the complete q-Krawtchouk matrix. -/
def fullCol (q : ℝ) (n j : ℕ) : Vec n := cut n fun i => P q n i j

@[simp] theorem fullCol_last (q : ℝ) (n j : ℕ) : fullCol q n j (Fin.last n) = 1 :=
  P_last q n j

theorem T_fullCol {q : ℝ} (hq : 1 < q) {n j : ℕ} (hj : j ≤ n) :
    T q n (fullCol q n j) = (q ^ (n - j) - q ^ j) • fullCol q n j := by
  funext i
  unfold fullCol
  rw [T_apply]
  exact P_diff hq (Nat.le_of_lt_succ i.isLt) hj

/-- An even-row column, defined for the whole original column range `0 ≤ j ≤ 2*N`. -/
def evenCol (q : ℝ) (N j : ℕ) : Vec N := cut N fun i => P q (2 * N) (2 * i) j

@[simp] theorem evenCol_last (q : ℝ) (N j : ℕ) : evenCol q N j (Fin.last N) = 1 :=
  P_last q (2 * N) j

theorem L_evenCol {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2 * N) :
    L q N (evenCol q N j) = ((q ^ (2 * N - j) - q ^ j) ^ 2) • evenCol q N j := by
  change L q N (evenPart N (fullCol q (2 * N) j)) = _
  rw [L_square hq, sq, mul_apply_eq_comp, T_fullCol hq hj, map_smul, T_fullCol hq hj,
    smul_smul, sq]
  rfl

/-- The unsquared spectrum is simple in every degree. -/
theorem full_strictAnti {q : ℝ} (hq : 1 < q) (n : ℕ) :
    StrictAnti (fun j : Fin (n + 1) => q ^ (n - j.val) - q ^ j.val) := by
  intro i j hij
  have h : i.val < j.val := hij
  exact sub_lt_sub (pow_lt_pow_right₀ hq (show n - j.val < n - i.val by omega))
    (pow_lt_pow_right₀ hq h)

/-- Retaining columns `0..N` removes the multiplicities caused by squaring. -/
theorem even_strictAnti {q : ℝ} (hq : 1 < q) (N : ℕ) :
    StrictAnti (fun j : Fin (N + 1) => (q ^ (2 * N - j.val) - q ^ j.val) ^ 2) := by
  intro i j hij
  have h : i.val < j.val := hij
  have hn (k : Fin (N + 1)) : 0 ≤ q ^ (2 * N - k.val) - q ^ k.val :=
    sub_nonneg.mpr (pow_le_pow_right₀ hq.le (by omega))
  exact (sq_lt_sq₀ (hn j) (hn i)).mpr
    (sub_lt_sub
      (pow_lt_pow_right₀ hq (show 2 * N - j.val < 2 * N - i.val by omega))
      (pow_lt_pow_right₀ hq h))

theorem fullCol_independent {q : ℝ} (hq : 1 < q) (n : ℕ) :
    LinearIndependent ℝ (fun j : Fin (n + 1) => fullCol q n j) := by
  apply (T q n).eigenvectors_linearIndependent' _ (full_strictAnti hq n).injective
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr (T_fullCol hq (Nat.le_of_lt_succ j.isLt)), ?_⟩
  intro h
  simpa using congrFun h (Fin.last n)

theorem evenCol_independent {q : ℝ} (hq : 1 < q) (N : ℕ) :
    LinearIndependent ℝ (fun j : Fin (N + 1) => evenCol q N j) := by
  apply (L q N).eigenvectors_linearIndependent' _ (even_strictAnti hq N).injective
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr (L_evenCol hq (show j.val ≤ 2 * N by omega)), ?_⟩
  intro h
  simpa using congrFun h (Fin.last N)

/-- The full spectral basis, without a parity assumption on `n`. -/
def fullBasis {q : ℝ} (hq : 1 < q) (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (Vec n) :=
  basisOfLinearIndependentOfCardEqFinrank (fullCol_independent hq n)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

@[simp] theorem fullBasis_apply {q : ℝ} (hq : 1 < q) (n : ℕ) (j : Fin (n + 1)) :
    fullBasis hq n j = fullCol q n j := by
  simp [fullBasis]

/-- The even spectral basis, including the zero mode at `j = N`. -/
def evenBasis {q : ℝ} (hq : 1 < q) (N : ℕ) : Module.Basis (Fin (N + 1)) ℝ (Vec N) :=
  basisOfLinearIndependentOfCardEqFinrank (evenCol_independent hq N)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

@[simp] theorem evenBasis_apply {q : ℝ} (hq : 1 < q) (N : ℕ) (j : Fin (N + 1)) :
    evenBasis hq N j = evenCol q N j := by
  simp [evenBasis]

theorem lower_pos {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 0 < i) : 0 < lower q i :=
  mul_pos (sub_pos.mpr (one_lt_pow₀ hq (by omega)))
    (sub_pos.mpr ((one_lt_div (lt_trans zero_lt_one hq)).mpr
      (by simpa using pow_lt_pow_right₀ hq (show 1 < 2 * i by omega))))

/-- Downward uniqueness. This is independent of the spectral formula and needs
only the nonvanishing lower diagonal. -/
theorem L_unique {q : ℝ} (hq : 1 < q) {N : ℕ} {μ : ℝ} {v w : Vec N}
    (hv : L q N v = μ • v) (hw : L q N w = μ • w)
    (hlast : v (Fin.last N) = w (Fin.last N)) : v = w := by
  obtain ⟨f, rfl⟩ := exists_cut v
  obtain ⟨g, rfl⟩ := exists_cut w
  change f N = g N at hlast
  suffices hd : ∀ i, i ≤ N → ∀ k, i ≤ k → k ≤ N → f k = g k by
    funext i
    exact hd 0 (Nat.zero_le N) i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro k hk hk'
    rwa [le_antisymm hk' hk]
  | of_succ i hi ih =>
    intro k hk hk'
    by_cases he : i = k
    · subst k
      let t : Fin (N + 1) := ⟨i + 1, by omega⟩
      have hf := congrFun hv t
      have hg := congrFun hw t
      rw [L_apply hq] at hf hg
      change lower q (i+1) * f i + middle q N (i+1) * f (i+1) +
        upper q N (i+1) * f (i+2) = μ * f (i+1) at hf
      change lower q (i+1) * g i + middle q N (i+1) * g (i+1) +
        upper q N (i+1) * g (i+2) = μ * g (i+1) at hg
      have hu : upper q N (i+1) * f (i+2) = upper q N (i+1) * g (i+2) := by
        by_cases ht : i + 1 = N
        · simp [upper, ht]
        · rw [ih (i+2) (by omega) (by omega)]
      rw [ih (i+1) le_rfl (by omega), hu, ← hg] at hf
      exact mul_left_cancel₀ (lower_pos hq (Nat.succ_pos i)).ne'
        (add_right_cancel (add_right_cancel hf))
    · exact ih k (by omega) hk'

theorem evenCol_reflect {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2 * N) :
    evenCol q N (2 * N - j) = evenCol q N j := by
  have h := L_evenCol hq (Nat.sub_le (2 * N) j)
  rw [Nat.sub_sub_self hj, ← neg_sub (q ^ (2 * N - j)) (q ^ j), neg_sq] at h
  exact L_unique hq h (L_evenCol hq hj) (by simp)

/-- The last row determines the eigenvalue of any commuting operator. -/
theorem diagonal_of_commute {q : ℝ} (hq : 1 < q) {N : ℕ} (A : Module.End ℝ (Vec N))
    (hc : Commute (L q N) A) {j : ℕ} (hj : j ≤ 2 * N) :
    A (evenCol q N j) = A (evenCol q N j) (Fin.last N) • evenCol q N j := by
  apply L_unique hq (μ := (q ^ (2 * N - j) - q ^ j) ^ 2)
  · rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, L_evenCol hq hj, map_smul]
  · rw [map_smul, L_evenCol hq hj, smul_comm]
  · simp

/-- A matrix in the commutant is determined by its last row. -/
theorem eq_of_commute_of_last {q : ℝ} (hq : 1 < q) {N : ℕ} {A B : Module.End ℝ (Vec N)}
    (ha : Commute (L q N) A) (hb : Commute (L q N) B)
    (hlast : ∀ v, A v (Fin.last N) = B v (Fin.last N)) : A = B := by
  apply (evenBasis hq N).ext
  intro j
  have hj : j.val ≤ 2 * N := by omega
  rw [evenBasis_apply, diagonal_of_commute hq A ha hj, hlast, ← diagonal_of_commute hq B hb hj]

/-- The first coordinate cannot vanish. The forward recursion would then force
all entries, including the normalized last one, to vanish. -/
theorem P_zero_ne {q : ℝ} (hq : 1 < q) {n j : ℕ} (hj : j ≤ n) : P q n 0 j ≠ 0 := by
  intro h
  have hz (i : ℕ) (hi : i ≤ n) : P q n i j = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact h
      | succ i =>
        have he := P_diff hq (show i ≤ n by omega) hj
        rw [ih i (by omega) (by omega), ih (i-1) (by omega) (by omega),
          mul_zero, zero_add, mul_zero] at he
        exact (mul_eq_zero.mp he).resolve_left (sub_pos.mpr (pow_lt_pow_right₀ hq hi)).ne'
  exact one_ne_zero ((P_last q n j).symm.trans (hz n le_rfl))

theorem evenCol_zero_ne {q : ℝ} (hq : 1 < q) {N j : ℕ} (hj : j ≤ 2 * N) :
    evenCol q N j 0 ≠ 0 := P_zero_ne hq hj

end RamifiedSiegelSeries

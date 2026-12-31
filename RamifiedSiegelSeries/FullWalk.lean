module

public import RamifiedSiegelSeries.ComplexBasis

/-!
# Completion from one row in all degrees

Set `D₀ = 1` and recursively form `Dᵢ₊₁` from `Dᵢ T` and `Dᵢ₋₁`.
Each `Dᵢ` commutes with the tridiagonal operator, and its zeroth row is
the i-th coordinate functional. Thus the zeroth row is a cyclic covector.
It determines exactly one commuting matrix. Neither this construction nor
the proof of commutation uses a spectral decomposition.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset

abbrev CVec (n : ℕ) := Fin (n+1) → ℂ
abbrev CRow (n : ℕ) := CVec n →ₗ[ℂ] ℂ

variable {q : ℝ} {n i j : ℕ} {r : CRow n}

/-- Complexification of the tridiagonal q-Krawtchouk operator. -/
def cT (q : ℝ) (n : ℕ) : Module.End ℂ (CVec n) :=
  LinearMap.pi fun i : Fin (n+1) =>
    ((q:ℂ)^i.val-1) • (LinearMap.proj ⟨i.val-1, by omega⟩ : CRow n) +
    ((q:ℂ)^n-(q:ℂ)^i.val) • (LinearMap.proj ⟨min (i.val+1) n, by omega⟩ : CRow n)

theorem cT_apply (q : ℝ) (v : CVec n) (i : Fin (n+1)) :
    cT q n v i =
      ((q:ℂ)^i.val-1) * v ⟨i.val-1, by omega⟩ +
      ((q:ℂ)^n-(q:ℂ)^i.val) * v ⟨min (i.val+1) n, by omega⟩ := rfl

theorem cT_at (q : ℝ) (v : CVec n) (hi : i < n) :
    cT q n v ⟨i, by omega⟩ =
      ((q:ℂ)^i-1) * v ⟨i-1, by omega⟩ +
      ((q:ℂ)^n-(q:ℂ)^i) * v ⟨i+1, by omega⟩ := by
  simp only [cT_apply, min_eq_left (show i+1 ≤ n by omega)]

private theorem upward_ne (hq : 1 < q) (hi : i < n) : (q:ℂ)^n - (q:ℂ)^i ≠ 0 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
  exact (sub_pos.mpr (pow_lt_pow_right₀ hq hi)).ne'

/-- Two consecutive operator polynomials. At step zero both entries are
the identity, since the coefficient of the previous term vanishes. -/
def walkPair (q : ℝ) (n : ℕ) :
    ℕ → Module.End ℂ (CVec n) × Module.End ℂ (CVec n) :=
  Nat.rec (motive := fun _ => Module.End ℂ (CVec n) × Module.End ℂ (CVec n))
    (1, 1) fun i d =>
    (d.2, ((q:ℂ)^n-(q:ℂ)^i)⁻¹ • (d.2 * cT q n - ((q:ℂ)^i-1) • d.1))

/-- Operator polynomials dual to the coordinates, in the sense of
`walkPoly_first`. The finite construction uses only indices `i ≤ n`. -/
def walkPoly (q : ℝ) (n i : ℕ) : Module.End ℂ (CVec n) :=
  (walkPair q n i).2

@[simp] theorem walkPoly_zero (q : ℝ) (n : ℕ) : walkPoly q n 0 = 1 := rfl

theorem walkPoly_succ (q : ℝ) (n i : ℕ) :
    walkPoly q n (i+1) = ((q:ℂ)^n-(q:ℂ)^i)⁻¹ •
      (walkPoly q n i * cT q n - ((q:ℂ)^i-1) • walkPoly q n (i-1)) := by
  cases i <;> rfl

theorem walkPoly_commute (q : ℝ) (n i : ℕ) : Commute (cT q n) (walkPoly q n i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact Commute.one_right (cT q n)
    | succ i =>
      rw [walkPoly_succ]
      exact (((ih i (by omega)).mul_right (Commute.refl _)).sub_right
        ((ih (i-1) (by omega)).smul_right _)).smul_right _

theorem walkPoly_first (hq : 1 < q) (hi : i ≤ n) (v : CVec n) :
    walkPoly q n i v 0 = v ⟨i, by omega⟩ := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [walkPoly_succ]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [ih i (by omega) (by omega), ih (i-1) (by omega) (by omega),
        cT_at q v hi, add_sub_cancel_left, inv_mul_cancel_left₀ (upward_ne hq hi)]

/-- The row obtained at step i is the initial functional composed with `Dᵢ`. -/
def walk (q : ℝ) (n : ℕ) (r : CRow n) : Module.End ℂ (CVec n) :=
  LinearMap.pi fun i : Fin (n+1) => r.comp (walkPoly q n i)

theorem walk_apply (q : ℝ) (n : ℕ) (r : CRow n) (v : CVec n) (i : Fin (n+1)) :
    walk q n r v i = r (walkPoly q n i v) := rfl

@[simp] theorem walk_first (q : ℝ) (n : ℕ) (r : CRow n) (v : CVec n) :
    walk q n r v 0 = r v := rfl

/-- Forward row recursion, including the first step with zero lower coefficient. -/
theorem walk_succ (q : ℝ) (r : CRow n) (v : CVec n) (hi : i < n) :
    walk q n r v ⟨i+1, by omega⟩ =
      (walk q n r (cT q n v) ⟨i, by omega⟩ -
        ((q:ℂ)^i-1) * walk q n r v ⟨i-1, by omega⟩) / ((q:ℂ)^n-(q:ℂ)^i) := by
  simp only [walk_apply, walkPoly_succ, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]

/-- Uniqueness follows from the forward recurrence in rows below the last. -/
theorem walk_unique_of_rows (hq : 1 < q) {A : Module.End ℂ (CVec n)}
    (ha : ∀ (v : CVec n) (i : ℕ) (hi : i < n),
      cT q n (A v) ⟨i, by omega⟩ = A (cT q n v) ⟨i, by omega⟩)
    (hr : ∀ v, A v 0 = r v) : A = walk q n r := by
  have he (i : ℕ) (hi : i ≤ n) (v : CVec n) :
      A v ⟨i, by omega⟩ = walk q n r v ⟨i, by omega⟩ := by
    induction i using Nat.strong_induction_on generalizing v with
    | ind i ih =>
      cases i with
      | zero => exact hr v
      | succ i =>
        have hs := cT_at q (A v) (show i < n from hi)
        rw [ha v i hi] at hs
        rw [walk_succ q r v hi, ← ih i (by omega) (by omega),
          ← ih (i-1) (by omega) (by omega), hs, add_sub_cancel_left,
          mul_div_cancel_left₀ _ (upward_ne hq hi)]
  apply LinearMap.ext
  intro v
  funext i
  exact he i.val (by omega) v

theorem walk_unique (hq : 1 < q) {A : Module.End ℂ (CVec n)}
    (ha : Commute (cT q n) A) (hr : ∀ v, A v 0 = r v) : A = walk q n r := by
  refine walk_unique_of_rows hq (fun v i hi => ?_) hr
  rw [← mul_apply_eq_comp, ha.eq, mul_apply_eq_comp]

theorem row_expansion (r : CRow n) (v : CVec n) :
    r v = ∑ j : Fin (n+1), r (Pi.single j 1) * v j := by
  have he : v = ∑ j : Fin (n+1), v j • (Pi.single j 1 : CVec n) := by
    funext i
    simp [Pi.single_apply, mul_ite]
  conv => lhs; rw [he, map_sum]
  exact sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- The coefficients in the operator polynomial basis are exactly the first row. -/
theorem walk_expansion (hq : 1 < q) (n : ℕ) (r : CRow n) :
    walk q n r = ∑ j : Fin (n+1), r (Pi.single j 1) • walkPoly q n j := by
  let A := ∑ j : Fin (n+1), r (Pi.single j 1) • walkPoly q n j
  have hA : Commute (cT q n) A :=
    Commute.sum_right _ _ _ fun j _ ↦ (walkPoly_commute q n j).smul_right _
  have he : ∀ v, A v 0 = r v := by
    intro v
    rw [row_expansion r v]
    change (LinearMap.proj (0 : Fin (n+1)) : CRow n) (A v) = _
    unfold A
    rw [LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    change r (Pi.single j 1) * walkPoly q n j v 0 = _
    rw [walkPoly_first hq (Nat.le_of_lt_succ j.isLt)]
  exact (walk_unique hq hA he).symm

/-- The last row of the commutation equation follows from cyclicity of
the zeroth coordinate. The row recursion itself stops at step `n`. -/
theorem walk_commute (hq : 1 < q) (n : ℕ) (r : CRow n) : Commute (cT q n) (walk q n r) := by
  rw [walk_expansion hq]
  exact Commute.sum_right _ _ _ fun j _ ↦ (walkPoly_commute q n j).smul_right _

theorem cT_fullCol (hq : 1 < q) (hj : j ≤ n) :
    cT q n (cFullCol q 1 n j) =
      ((q:ℂ)^(n-j) - (q:ℂ)^j) • cFullCol q 1 n j := by
  funext k
  have he := congrArg Complex.ofReal (congrFun (T_fullCol hq hj) k)
  simp only [T, coord, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    min_eq_left (show k.val-1 ≤ n by omega)] at he
  simpa only [cT_apply, cFullCol, one_pow, one_mul, Pi.smul_apply, smul_eq_mul] using he

/-- Forward uniqueness for the complex difference equation. -/
theorem cT_unique (hq : 1 < q) {v w : CVec n} {μ : ℂ}
    (hv : cT q n v = μ • v) (hw : cT q n w = μ • w) (h₀ : v 0 = w 0) : v = w := by
  have he (i : ℕ) (hi : i ≤ n) : v ⟨i, by omega⟩ = w ⟨i, by omega⟩ := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact h₀
      | succ i =>
        have hs := congrFun hv ⟨i, by omega⟩
        have ht := congrFun hw ⟨i, by omega⟩
        rw [cT_at q v hi, Pi.smul_apply, ih i (by omega) (by omega),
          ih (i-1) (by omega) (by omega)] at hs
        rw [cT_at q w hi, Pi.smul_apply] at ht
        exact mul_left_cancel₀ (upward_ne hq hi) (add_left_cancel (hs.trans ht.symm))
  funext i
  exact he i.val (by omega)

/-- A single evaluation of the first row determines the action on the
entire column, including the middle column in even degree. -/
theorem walk_eigen {μ : ℂ} (hq : 1 < q) (hj : j ≤ n)
    (hr : r (cFullCol q 1 n j) = μ * cFullCol q 1 n j 0) :
    walk q n r (cFullCol q 1 n j) = μ • cFullCol q 1 n j := by
  apply cT_unique hq (μ := (q:ℂ)^(n-j) - (q:ℂ)^j)
  · rw [← mul_apply_eq_comp, (walk_commute hq n r).eq, mul_apply_eq_comp,
      cT_fullCol hq hj, map_smul]
  · rw [map_smul, cT_fullCol hq hj, smul_comm]
  · exact hr

private theorem cT_support (q : ℝ) (v : CVec n)
    (hv : ∀ j : Fin (n+1), (i+1+j.val)%2 = n%2 → v j = 0)
    (j : Fin (n+1)) (hj : (i+j.val)%2 = n%2) : cT q n v j = 0 := by
  rw [cT_apply]
  have hd : ((q:ℂ)^j.val-1) * v ⟨j.val-1, by omega⟩ = 0 := by
    by_cases h : j.val = 0
    · simp [h]
    rw [hv _ (by simp only; omega), mul_zero]
  have hu : ((q:ℂ)^n-(q:ℂ)^j.val) * v ⟨min (j.val+1) n, by omega⟩ = 0 := by
    by_cases h : j.val = n
    · simp [h]
    rw [hv _ (by simp only; omega), mul_zero]
  rw [hd, hu, add_zero]

/-- In row `i`, only input positions of parity `n-i` contribute. -/
theorem walk_support (q : ℝ) (hr : ∀ j : Fin (n+1), j.val%2 ≠ n%2 → r (Pi.single j 1) = 0)
    (hi : i ≤ n) (v : CVec n) (hv : ∀ j : Fin (n+1), (i+j.val)%2 = n%2 → v j = 0) :
    walk q n r v ⟨i, by omega⟩ = 0 := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih =>
    cases i with
    | zero =>
      change r v = 0
      rw [row_expansion]
      refine sum_eq_zero fun j _ ↦ ?_
      by_cases h : j.val%2 = n%2
      · rw [hv j (by simpa using h), mul_zero]
      · rw [hr j h, zero_mul]
    | succ i =>
      rw [walk_succ q r v hi, ih i (by omega) (by omega) _ (cT_support q v hv)]
      by_cases h : i = 0
      · simp [h]
      rw [ih (i-1) (by omega) (by omega) v (fun j hj ↦ hv j (by omega))]
      simp

/-- Matrix form of the parity rule. -/
theorem walk_parity (q : ℝ) (hr : ∀ j : Fin (n+1), j.val%2 ≠ n%2 → r (Pi.single j 1) = 0)
    (i j : Fin (n+1)) (hij : (i.val+j.val)%2 ≠ n%2) :
    walk q n r (Pi.single j 1) i = 0 := by
  refine walk_support q hr (Nat.le_of_lt_succ i.isLt) _ fun k hk ↦ ?_
  exact Pi.single_eq_of_ne (fun e : k = j ↦ hij (e ▸ hk)) 1

end RamifiedSiegelSeries

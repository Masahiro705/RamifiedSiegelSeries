module

public import RamifiedSiegelSeries.IntegralComparison

/-! # The tridiagonal operator in the coordinates of the standard sections

The upper coefficient counts all choices of a residue scalar. The lower
coefficient carries the sign of the square of a simple Weyl representative.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset

variable {n : ℕ} {q : ℝ} {β ε u : ℂ}

def adjacency (q : ℝ) (ε : ℂ) (n : ℕ) : Module.End ℂ (CVec n) :=
  LinearMap.pi fun i : Fin (n+1) =>
    (((q:ℂ)^i.val-1) * ε) • (LinearMap.proj ⟨i.val-1, by omega⟩ : CRow n) +
    (((q:ℂ)^n-(q:ℂ)^i.val) * (q:ℂ)) •
      (LinearMap.proj ⟨min (i.val+1) n, by omega⟩ : CRow n)

theorem adjacency_apply (q : ℝ) (ε : ℂ) (v : CVec n) (i : Fin (n+1)) :
    adjacency q ε n v i =
      ((q:ℂ)^i.val-1) * ε * v ⟨i.val-1, by omega⟩ +
      ((q:ℂ)^n-(q:ℂ)^i.val) * (q:ℂ) * v ⟨min (i.val+1) n, by omega⟩ := rfl

def gauge (β : ℂ) (v : CVec n) : CVec n := fun i => β^i.val * v i

theorem adjacency_gauge (hq : 1 < q) (hβ : β ^ 2 = ε / (q : ℂ)) (v : CVec n) :
    adjacency q ε n (gauge β v) = ((q:ℂ) * β) • gauge β (cT q n v) := by
  have he := (eq_div_iff (Full.nz hq)).mp hβ
  funext i
  rw [adjacency_apply, Pi.smul_apply, smul_eq_mul]
  unfold gauge
  rw [cT_apply, mul_add, mul_add]
  congr 1
  · by_cases hi : i.val = 0
    · simp [hi]
    dsimp only
    rw [← he, show β^i.val = β^(i.val-1)*β from by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring
  · by_cases hi : i.val = n
    · simp [hi]
    dsimp only
    simp only [min_eq_left (show i.val+1 ≤ n by omega), pow_succ]
    ring

theorem fullM_gauge (q : ℝ) (u β : ℂ) (v : CVec n) :
    fullM q u β n *ᵥ gauge β v = β^n • gauge β (fullBlock q u n *ᵥ v) := by
  funext i
  simp only [fullM, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, gauge, ← mul_assoc (β^n), ← pow_add, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (show k.val ≤ n+i.val by omega)]

theorem rawMatrix_adjacency (hq : 1 < q) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (hβ : β^2 = ε/(q:ℂ)) (h0 : β ≠ 0)
    (v : CVec n) :
    adjacency q ε n (rawMatrix q u β n *ᵥ v) =
      rawMatrix q u β n *ᵥ adjacency q ε n v := by
  let w : CVec n := fun i => v i / β^i.val
  have hw : v = gauge β w := funext fun i => (mul_div_cancel₀ (v i) (pow_ne_zero i.val h0)).symm
  have hc := DFunLike.congr_fun (fullBlock_commute hq hu hr) w
  change cT q n (fullBlock q u n *ᵥ w) = fullBlock q u n *ᵥ cT q n w at hc
  rw [hw, rawMatrix_eq hq hu hr, fullM_gauge, map_smul, adjacency_gauge hq hβ, hc,
    adjacency_gauge hq hβ, Matrix.mulVec_smul, fullM_gauge, smul_comm]

/-- Cyclicity of the first coordinate, using just the columns of the
commutator and the nonvanishing outer diagonal. -/
theorem zero_of_adjacency (hq : 1 < q) {A : Square n}
    (hc : ∀ j, adjacency q ε n (A *ᵥ Pi.single j 1) = A *ᵥ adjacency q ε n (Pi.single j 1))
    (he : ∀ j, A 0 j = 0) : A = 0 := by
  suffices H : ∀ i : ℕ, ∀ hi : i ≤ n, ∀ j, A ⟨i,by omega⟩ j = 0 from
    Matrix.ext fun i j => H i.val (by omega) j
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact fun _ => he
    | succ i =>
      intro hi j
      have h := congrFun (hc j) ⟨i,by omega⟩
      have hz : (A *ᵥ adjacency q ε n (Pi.single j 1)) ⟨i,by omega⟩ = 0 := by
        simp [mulVec, dotProduct, ih i (by omega) (by omega)]
      rw [hz, adjacency_apply, mulVec_single_one] at h
      simp only [Matrix.col_apply, ih (i-1) (by omega) (by omega), mul_zero, zero_add,
        min_eq_left hi] at h
      have ha : (q:ℂ)^n-(q:ℂ)^i ≠ 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact (sub_pos.mpr (pow_lt_pow_right₀ hq hi)).ne'
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (Full.nz hq))

end RamifiedSiegelSeries.Local

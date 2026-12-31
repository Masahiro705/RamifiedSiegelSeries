module

public import RamifiedSiegelSeries.GaugedReflection
public import RamifiedSiegelSeries.FullEdge

/-! # The complete intertwining matrix in every degree

The hypotheses on the spectral variable concern the displayed quotients only.
No commutation, transformation or spectral identity is assumed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix Finset

variable {q : ℝ} {u β : ℂ} {n j N : ℕ}

theorem fullRecurrence (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n) :
    Full.Recurrence q ((q:ℂ)^n) (u*q/(q:ℂ)^n) n :=
  Full.recurrence hq (div_ne_zero (mul_ne_zero hu (Full.nz hq))
    (pow_ne_zero _ (Full.nz hq))) hr

theorem fullBlock_commute (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n) :
    Commute (cT q n) (fullBlock q u n).mulVecLin := by
  rw [fullBlock_eq_walk hq u n (fullRecurrence hq hu hr)]
  exact walk_commute hq n _

theorem fullBlock_first (q : ℝ) (u : ℂ) (n : ℕ) (k : Fin (n+1)) :
    fullBlock q u n 0 k =
      if (n-k.val)%2 = 0 then
        revWeight q n (n-k.val) * headFactor q (u*q/(q:ℂ)^n) ((n-k.val)/2)
      else 0 := by
  simp only [fullBlock, of_apply, Full.kernel, Fin.val_zero, Nat.zero_mod, Nat.zero_div,
    pow_zero, mul_one, one_mul, eq_comm (a := (0:ℕ)) (b := (n-k.val)%2),
    Full.series_swap _ _ _ _ 0 _, series_zero_right, mul_ite, mul_zero]

theorem full_first_eval (hq : 1 < q) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (hj : j ≤ n) :
    (fullBlock q u n *ᵥ cFullCol q 1 n j) 0 = fullEval q u n j * cFullCol q 1 n j 0 := by
  rcases show (∃ N, n = 2*N) ∨ (∃ N, n = 2*N+1) by
    by_cases h : n%2 = 0
    · exact .inl ⟨n/2, by omega⟩
    · exact .inr ⟨n/2, by omega⟩ with ⟨N, rfl⟩ | ⟨N, rfl⟩
  · rw [fullEval_even]
    refine first_row_even hq u hj (fullBlock q u (2*N) 0) ?_ ?_
    · intro k hk
      rw [fullBlock_first, ite_eq_right (by omega)]
    · intro i
      rw [fullBlock_first, ite_eq_left (by dsimp; omega)]
      simp only [show 2*N-2*i.val = 2*(N-i.val) by omega, Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact revWeight_even hq hu (by omega) (fun k hk => hr k (by omega))
  · rw [fullEval_odd]
    refine first_row_odd hq u hj (fullBlock q u (2*N+1) 0) ?_ ?_
    · intro k hk
      rw [fullBlock_first, ite_eq_right (by omega)]
    · intro i
      rw [fullBlock_first, ite_eq_left (by dsimp; omega)]
      simp only [show 2*N+1-(2*i.val+1) = 2*(N-i.val) by omega, Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact revWeight_odd hq hu (by omega) (fun k hk => hr k (by omega))

/-- The two endpoint evaluations determine every column by forward propagation. -/
theorem fullEigen (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n) :
    FullEigen q u n := by
  intro j hj
  rw [← Matrix.mulVecLin_apply, fullBlock_eq_walk hq u n (fullRecurrence hq hu hr)]
  exact walk_eigen hq hj (full_first_eval hq hu hr hj)

theorem fullM_reflect (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (β : ℂ) (i j : Fin (n+1)) (h : n ≤ i.val+j.val) :
    β^(2*j.val) * fullM q u β n i j * (q:ℂ)^((n-1)*i.val) =
      u^((i.val+j.val-n)/2) * (q:ℂ)^((n-1)*(i.val+j.val)/2) *
        (β^(2*i.val) * fullM q u β n i.rev j.rev) :=
  fullM_reflect_of hq u β n (fullRecurrence hq hu hr) i j h

theorem fullM_last (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (β : ℂ) (j : Fin (n+1)) :
    fullM q u β n (Fin.last n) j =
      if j.val%2 = 0 then β^(2*n-j.val) * revWeight q n (n-j.val) *
        (u*q/(q:ℂ)^n)^(j.val/2) * headFactor q (u*q/(q:ℂ)^n) (j.val/2) else 0 :=
  fullM_last_of hq u β n (fullRecurrence hq hu hr) j

theorem fullM_eigen (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (β : ℂ) (hj : j ≤ n) :
    fullM q u β n *ᵥ cFullCol q β n j =
      (β^n * fullEval q u n j) • cFullCol q β n j :=
  fullM_eigen_of (fullEigen hq hu hr) β hj

theorem full_diagonalization (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) :
    (fullK q β n)⁻¹ * fullM q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullEval q u n j) :=
  full_diagonalization_of hq hβ (fullEigen hq hu hr)

theorem full_diagonalization_poch (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ j : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j.val ≠ 0) :
    (fullK q β n)⁻¹ * fullM q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullLambdaZero q u n * fullRatio q u n j) :=
  full_diagonalization_poch_of hq hβ hu (fullEigen hq hu hr) hden

theorem fullM_inversion (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (hi : Full.Regular q (u⁻¹*q/(q:ℂ)^n) n) :
    fullM q u β n * fullM q u⁻¹ β n =
      ((β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n)) • (1 : Square n) :=
  fullM_inversion_of hq hβ hu (fullEigen hq hu hr) (fullEigen hq (inv_ne_zero hu) hi)

/-- The previously studied block is literally a submatrix. -/
theorem fullM_even (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^(2*N)) (2*N)) :
    (fullM q u β (2*N)).submatrix (evenIndex N) (evenIndex N) = M q u β N :=
  fullM_even_of hq hβ (fullEigen hq hu hr)

end RamifiedSiegelSeries

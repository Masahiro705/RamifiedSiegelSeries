module

public import RamifiedSiegelSeries.RawPrefactor
public import RamifiedSiegelSeries.RawKernel

/-! # From the original four terminating series to a single matrix -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix Finset

/-- A single admissible entry in the original asymmetric formula.
The block has order N+1, and its original row and column are 2I+e and 2J+d. -/
def rawEntry (q u β : ℂ) (N e d I J : ℕ) : ℂ :=
  let n := 2*N+e+d
  β^(n+(2*I+e)-(2*J+d)) * rawPrefactor q u N e d I J * rawSeries q u n I (N-J) e

/-- Dispatch by row and column parity, without using any spectral data. -/
def rawMatrix (q : ℝ) (u β : ℂ) (n : ℕ) : Square n :=
  Matrix.of fun i j =>
    let e := i.val%2
    let d := j.val%2
    if (i.val+j.val)%2 = n%2 then
      rawEntry q u β ((n-e-d)/2) e d (i.val/2) (j.val/2)
    else 0

variable {q : ℝ} {u β : ℂ} {N e d I J n : ℕ}

theorem rawEntry_eq (hq : 1 < q) (hu : u ≠ 0) (β : ℂ)
    (he : e ≤ 1) (hd : d ≤ 1) (hi : I ≤ N) (hj : J ≤ N)
    (hr : Full.Regular q (u*q/(q:ℂ)^(2*N+e+d)) (2*N+e+d)) :
    rawEntry q u β N e d I J =
      fullM q u β (2*N+e+d) ⟨2*I+e, by omega⟩ ⟨2*J+d, by omega⟩ := by
  have hp := rawPrefactor_eq hq hu he hd hi (Nat.add_sub_of_le hj) hr
  dsimp only at hp
  simp only [rawEntry, hp, fullM, of_apply, fullBlock,
    show 2*N+e+d-(2*J+d) = 2*(N-J)+e by omega]
  rw [Full.kernel_raw hq u he (by omega)]
  simp only [mul_assoc]

private theorem reindex (q : ℝ) (u β : ℂ) {m n : ℕ} (hm : m = n)
    (a b : Fin (m+1)) (i j : Fin (n+1)) (hi : a.val = i.val) (hj : b.val = j.val) :
    fullM q u β m a b = fullM q u β n i j := by
  subst m
  rw [Fin.ext hi, Fin.ext hj]

/-- Equality of all four explicit block formulas with the reversed kernel. -/
theorem rawMatrix_eq (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (β : ℂ) :
    rawMatrix q u β n = fullM q u β n := by
  ext i j
  simp only [rawMatrix, of_apply]
  split
  · rename_i h
    let N := (n-i.val%2-j.val%2)/2
    have hn : 2*N+i.val%2+j.val%2 = n := by unfold N; omega
    have he := rawEntry_eq hq hu β (show i.val%2 ≤ 1 by omega) (show j.val%2 ≤ 1 by omega)
      (show i.val/2 ≤ N by omega) (show j.val/2 ≤ N by omega) (by rw [hn]; exact hr)
    rw [he]
    exact reindex q u β hn _ _ _ _ (by dsimp; omega) (by dsimp; omega)
  · exact (fullM_support q u β n i j (by omega)).symm

theorem rawMatrix_continued (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (β : ℂ) : rawMatrix q u β n = continuedM q u β n := by
  rw [rawMatrix_eq hq hu hr, continued_eq_fullM hq hu hr]

/-- The original sum, acting on any column in its original numbering. -/
theorem raw_eigen (hq : 1 < q) (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (β : ℂ) {m : ℕ} (hm : m ≤ n) (i : Fin (n+1)) :
    ∑ j : Fin (n+1), rawMatrix q u β n i j * cFullCol q β n m j =
      β^n * fullEval q u n m * cFullCol q β n m i := by
  rw [rawMatrix_eq hq hu hr]
  exact congrFun (fullM_eigen hq hu hr β hm) i

theorem raw_diagonalization (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) :
    (fullK q β n)⁻¹ * rawMatrix q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullEval q u n j) := by
  rw [rawMatrix_eq hq hu hr, full_diagonalization hq hβ hu hr]

theorem raw_diagonalization_poch (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ j : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) j.val ≠ 0) :
    (fullK q β n)⁻¹ * rawMatrix q u β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * fullLambdaZero q u n * fullRatio q u n j) := by
  rw [rawMatrix_eq hq hu hr, full_diagonalization_poch hq hβ hu hr hden]

theorem raw_inversion (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (hi : Full.Regular q (u⁻¹*q/(q:ℂ)^n) n) :
    rawMatrix q u β n * rawMatrix q u⁻¹ β n =
      ((β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n)) • (1 : Square n) := by
  rw [rawMatrix_eq hq hu hr, rawMatrix_eq hq (inv_ne_zero hu) hi, fullM_inversion hq hβ hu hr hi]

end RamifiedSiegelSeries

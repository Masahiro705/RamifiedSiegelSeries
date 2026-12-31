module

public import RamifiedSiegelSeries.GunjiUpCommutation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The quadratic U(p) eigenbasis and its inverse

The products below are obtained from the two directions of the
bidiagonal eigenvector recurrence. They give both triangular matrices
without inverting a matrix numerically or summing over paths.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Finset Matrix

variable (p X χ : ℂ) {n : ℕ}

def b (i j : ℕ) : ℂ :=
  if i ≤ j ∧ (j-i)%2 = 0 then
    ∏ k ∈ range ((j-i)/2), f p χ (i+2*k) / (d p X i - d p X (i+2*k+2))
  else 0

def c (i j : ℕ) : ℂ :=
  if i ≤ j ∧ (j-i)%2 = 0 then
    ∏ k ∈ range ((j-i)/2), f p χ (i+2*k) / (d p X j - d p X (i+2*k))
  else 0

def B (n : ℕ) := tri n (b p X χ)
def C (n : ℕ) := tri n (c p X χ)
def Δ (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  diagonal (fun i => d p X i.val)

@[simp] theorem B_diag (i : Fin (n+1)) : B p X χ n i i = 1 := by simp [B,tri,b]
@[simp] theorem C_diag (i : Fin (n+1)) : C p X χ n i i = 1 := by simp [C,tri,c]

theorem b_step {i j : ℕ} (h : i+2 ≤ j ∧ (j-i)%2 = 0) :
    b p X χ i j = b p X χ i (j-2) * (f p χ (j-2) / (d p X i - d p X j)) := by
  unfold b
  rw [ite_eq_left (by omega),ite_eq_left (by omega),
    show (j-i)/2 = (j-2-i)/2+1 by omega, prod_range_succ,
    show i+2*((j-2-i)/2) = j-2 by omega,Nat.sub_add_cancel (by omega)]

theorem c_step {i j : ℕ} (h : i+2 ≤ j ∧ (j-i)%2 = 0) :
    c p X χ i j = (f p χ i / (d p X j - d p X i)) * c p X χ (i+2) j := by
  unfold c
  rw [ite_eq_left (by omega),ite_eq_left (by omega),
    show (j-i)/2 = (j-(i+2))/2+1 by omega, prod_range_succ', mul_comm]
  simp only [mul_zero,add_zero]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [show i+2*(k+1)=i+2+2*k by omega]

variable {p X}

def Simple (p X : ℂ) (n : ℕ) : Prop := ∀ i j : ℕ, i < j → j ≤ n → d p X i ≠ d p X j

theorem B_mul_D (hs : Simple p X n) :
    B p X χ n * D p X χ n = Δ p X n * B p X χ n := by
  apply Matrix.ext
  intro i j
  rw [B,tri_D,Δ,diagonal_mul]
  simp only [tri,of_apply]
  by_cases h : i.val+2 ≤ j.val ∧ (j.val-i.val)%2 = 0
  · have hne := sub_ne_zero.mpr (hs i.val j.val (by omega) (by omega))
    rw [ite_eq_left (show 2 ≤ j.val by omega),b_step p X χ h]
    field_simp
    ring
  have he : (if 2 ≤ j.val then b p X χ i.val (j.val-2) * f p χ (j.val-2) else 0) = 0 := by
    split
    · rw [b, ite_eq_right (by omega),zero_mul]
    rfl
  rw [he,add_zero]
  by_cases hi : i.val = j.val
  · rw [hi,mul_comm]
  rw [b,ite_eq_right (by omega),zero_mul,mul_zero]

theorem D_mul_C (hs : Simple p X n) :
    D p X χ n * C p X χ n = C p X χ n * Δ p X n := by
  apply Matrix.ext
  intro i j
  rw [C,D_tri _ _ _ _ (fun i j h => by rw [c,ite_eq_right (by omega)]),Δ,mul_diagonal]
  simp only [tri,of_apply]
  by_cases h : i.val+2 ≤ j.val ∧ (j.val-i.val)%2 = 0
  · have hne := sub_ne_zero.mpr (hs i.val j.val (by omega) (by omega)).symm
    rw [c_step p X χ h]
    field_simp
    ring
  have he : c p X χ (i.val+2) j.val = 0 := by rw [c,ite_eq_right (by omega)]
  rw [he,mul_zero,add_zero]
  by_cases hi : i.val = j.val
  · rw [hi,mul_comm]
  rw [c,ite_eq_right (by omega),zero_mul,mul_zero]

abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def Upper (A : Square n) : Prop := ∀ i j, j < i → A i j = 0

theorem Upper.mul {A T : Square n} (ha : Upper A) (ht : Upper T) : Upper (A*T) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  rcases lt_or_ge k i with hk|hk
  · rw [ha i k hk, zero_mul]
  rw [ht k j (h.trans_le hk),mul_zero]

theorem Upper.diag {A T : Square n} (ha : Upper A) (ht : Upper T) (i : Fin (n+1)) :
    (A*T) i i = A i i * T i i := by
  rw [Matrix.mul_apply]
  apply sum_eq_single_of_mem i (mem_univ _)
  intro k _ hk
  rcases lt_or_gt_of_ne hk with hk|hk
  · rw [ha _ _ hk, zero_mul]
  rw [ht _ _ hk, mul_zero]

theorem B_upper : Upper (B p X χ n) := fun _ _ h => ite_eq_right (by omega)
theorem C_upper : Upper (C p X χ n) := fun _ _ h => ite_eq_right (by omega)
theorem M_upper : Upper (M p X χ n) := fun _ _ h => ite_eq_right (by omega)

theorem Simple.inj (hs : Simple p X n) (i j : Fin (n+1)) (he : d p X i.val = d p X j.val) :
    i = j := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hs _ _ h (by omega) he).elim
  · exact Fin.ext h
  exact (hs _ _ h (by omega) he.symm).elim

theorem Simple.diagonalize (hs : Simple p X n) {A : Square n}
    (ha : Δ p X n * A = A * Δ p X n) :
    A = diagonal (fun i => A i i) := by
  apply Matrix.ext
  intro i j
  rw [diagonal_apply]
  by_cases he : i = j
  · simp [he]
  rw [ite_eq_right he]
  have h := congrArg (fun T => T i j) ha
  change (Δ p X n * A) i j = (A * Δ p X n) i j at h
  rw [Δ,diagonal_mul,mul_diagonal,mul_comm (A i j)] at h
  exact (mul_eq_zero.mp (show (d p X i.val-d p X j.val) * A i j = 0 by
    rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr (mt (hs.inj i j) he))

theorem B_mul_C (hs : Simple p X n) : B p X χ n * C p X χ n = 1 := by
  have h : Δ p X n * (B p X χ n * C p X χ n) =
      B p X χ n * C p X χ n * Δ p X n := by
    rw [← mul_assoc,← B_mul_D χ hs,mul_assoc,D_mul_C χ hs,mul_assoc]
  rw [hs.diagonalize h]
  simp only [(B_upper χ).diag (C_upper χ),B_diag,C_diag,mul_one,diagonal_one]

theorem C_mul_B (hs : Simple p X n) : C p X χ n * B p X χ n = 1 :=
  mul_eq_one_comm.mp (B_mul_C χ hs)

theorem B_inv (hs : Simple p X n) : (B p X χ n)⁻¹ = C p X χ n :=
  Matrix.inv_eq_right_inv (B_mul_C χ hs)

/-- Simultaneous diagonalization. The eigenvalues of M need not be distinct. -/
theorem diagonalize (hp : Good p) (hs : Simple p X n) :
    B p X χ n * M p X χ n * C p X χ n = diagonal (eigen p X n) := by
  have h : Δ p X n * (B p X χ n * M p X χ n * C p X χ n) =
      B p X χ n * M p X χ n * C p X χ n * Δ p X n := by
    rw [← mul_assoc,← mul_assoc,← B_mul_D χ hs,mul_assoc _ _ (M p X χ n),D_mul_M hp,
        ← mul_assoc,mul_assoc,D_mul_C χ hs,mul_assoc]
    simp only [mul_assoc]
  rw [hs.diagonalize h]
  simp only [((B_upper χ).mul (M_upper χ)).diag (C_upper χ),
    (B_upper χ).diag (M_upper χ),B_diag,C_diag,M_diag,mul_one,one_mul]

theorem B_mul_M (hp : Good p) (hs : Simple p X n) :
    B p X χ n * M p X χ n = diagonal (eigen p X n) * B p X χ n := by
  rw [← diagonalize χ hp hs,mul_assoc,C_mul_B χ hs,mul_one]

theorem M_mul_C (hp : Good p) (hs : Simple p X n) :
    M p X χ n * C p X χ n = C p X χ n * diagonal (eigen p X n) := by
  rw [← diagonalize χ hp hs,← mul_assoc,← mul_assoc,C_mul_B χ hs,one_mul]

end RamifiedSiegelSeries.Gunji

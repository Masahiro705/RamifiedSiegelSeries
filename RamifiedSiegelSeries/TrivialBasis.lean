module

public import RamifiedSiegelSeries.TrivialUp

/-!
# Explicit diagonalization of the trivial-character cusp matrix

Two bidiagonal factors convert a pair of opposite parity-preserving
bases into the mixed-parity basis and its inverse. Their product
is evaluated using the auxiliary operator D.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji.Trivial
open Matrix Finset

variable (p X : ℂ) {n : ℕ}

def Generic (p X : ℂ) (n : ℕ) : Prop :=
  Regular p X n ∧ ∀ k : ℕ, k ≤ n+1 → X ≠ p^k

def B (n : ℕ) : Square n :=
  diagonal (fun i => (X - p^(i.val+1))⁻¹) * Gunji.B p X p⁻¹ n * J p X n

def C (n : ℕ) : Square n :=
  J' p X n * Gunji.C p X p n * diagonal (fun i => (X - p^i.val)⁻¹)

def wt (p : ℂ) (n : ℕ) : Square n := diagonal fun i => p^i.val

private theorem jump_sq (hp : p ≠ 0) (n : ℕ) :
    tri n (jump p) * tri n (jump p) =
      -(Matrix.of (fun i j : Fin (n+1) => shift p p⁻¹ i.val j.val) * wt p n) := by
  ext i j
  rw [jump_left p (jump p) (fun i j h => by simp [jump,show i+1 ≠ j by omega]),wt,
    Matrix.neg_apply,mul_diagonal,of_apply]
  by_cases h : i.val+2 = j.val
  · rw [jump,ite_eq_left h,shift,ite_eq_left h,f,← h,pow_succ p (i.val+1)]
    field_simp
  simp [jump,shift,h]

variable {p X}

theorem J_mul_J' (hp : p ≠ 0) (X : ℂ) (n : ℕ) :
    J p X n * J' p X n = (D p X p⁻¹ n - ((1+p)*X) • (1 : Square n)) * wt p n := by
  have commute : diagonal (fun i : Fin (n+1) => X-p^(i.val+1)) * tri n (jump p) =
      tri n (jump p) * diagonal (fun i : Fin (n+1) => X-p^i.val) := by
    ext i j
    rw [diagonal_mul,mul_diagonal]
    simp only [tri,of_apply,jump]
    split
    next h => rw [h,mul_comm]
    simp
  rw [J,J',sub_mul,mul_add,mul_add,commute,jump_sq p hp,D,sub_mul,add_mul]
  have he : (diagonal (fun i : Fin (n+1) => X-p^(i.val+1)) *
      diagonal (fun i : Fin (n+1) => X-p^i.val)) =
      diagonal (fun i : Fin (n+1) => d p X i.val) * wt p n - ((1+p)*X) • (1 : Square n) * wt p n := by
    ext i j
    simp only [wt,diagonal_mul,Matrix.sub_apply,Matrix.smul_mul,one_mul,Matrix.smul_apply,
      smul_eq_mul,diagonal_apply]
    split
    next h =>
      subst j
      unfold d
      rw [pow_succ]
      field_simp
      ring
    simp
  rw [he]
  abel

theorem wt_C (hp : p ≠ 0) (X : ℂ) (n : ℕ) :
    wt p n * Gunji.C p X p n = Gunji.C p X p⁻¹ n * wt p n := by
  ext i j
  rw [wt,diagonal_mul,mul_diagonal]
  simp only [Gunji.C,tri,of_apply]
  by_cases h : i.val ≤ j.val ∧ (j.val-i.val)%2 = 0
  · let r := (j.val-i.val)/2
    have he : i.val+2*r=j.val := by unfold r;omega
    rw [c_product X p hp he,c_product X p⁻¹ hp he,inv_pow,
      show p^j.val = p^i.val * (p^r)^2 by rw [← pow_mul,← pow_add];congr 1; omega]
    field_simp
  simp only [Gunji.c,ite_eq_right h,mul_zero,zero_mul]

theorem B_mul_C (hp : Good p) (h : Generic p X n) :
    B p X n * C p X n = 1 := by
  have hs := h.1.simple hp
  simp only [B,C,mul_assoc]
  rw [← mul_assoc (J p X n),J_mul_J' hp.1]
  simp only [mul_assoc]
  rw [← mul_assoc (wt p n),wt_C hp.1]
  simp only [mul_assoc]
  rw [← mul_assoc (Gunji.B p X p⁻¹ n),mul_sub,Gunji.B_mul_D _ hs,
    Matrix.mul_smul,mul_one,show Δ p X n * Gunji.B p X p⁻¹ n - ((1+p)*X) • Gunji.B p X p⁻¹ n =
      (Δ p X n - ((1+p)*X) • (1 : Square n)) * Gunji.B p X p⁻¹ n by
        rw [sub_mul,Matrix.smul_mul,one_mul],mul_assoc _ (Gunji.B p X p⁻¹ n),
    ← mul_assoc (Gunji.B p X p⁻¹ n),Gunji.B_mul_C _ hs,one_mul]
  ext i j
  simp only [wt,Δ,diagonal_mul,Matrix.sub_mul,Matrix.smul_mul,one_mul,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,diagonal_apply]
  by_cases hij : i = j
  · subst j
    have h0 := hp.1
    have h1 := sub_ne_zero.mpr (h.2 i.val (by omega))
    have h2 := sub_ne_zero.mpr (h.2 (i.val+1) (by omega))
    rw [ite_eq_left rfl,one_apply_eq]
    have he : (d p X i.val - (1+p)*X)*p^i.val = (X-p^(i.val+1))*(X-p^i.val) := by
      unfold d
      field_simp
      ring
    field_simp
    rw [mul_comm (p^i.val),mul_comm X (1+p),he]
  simp [hij]

theorem C_mul_B (hp : Good p) (h : Generic p X n) :
    C p X n * B p X n = 1 := mul_eq_one_comm.mp (B_mul_C hp h)

theorem B_inv (hp : Good p) (h : Generic p X n) :
    (B p X n)⁻¹ = C p X n := Matrix.inv_eq_right_inv (B_mul_C hp h)

theorem B_mul_M (hp : Good p) (hs : Simple p X n) :
    B p X n * M p X n = diagonal (eigen p X n) * B p X n := by
  rw [B,mul_assoc,J_mul_M _ hp,← mul_assoc, mul_assoc _ (Gunji.B p X p⁻¹ n),
    Gunji.B_mul_M _ hp hs,← mul_assoc,← mul_assoc,← mul_assoc]
  congr 2
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem diagonalize (hp : Good p) (h : Generic p X n) :
    B p X n * M p X n * C p X n = diagonal (eigen p X n) := by
  rw [B_mul_M hp (h.1.simple hp),mul_assoc,B_mul_C hp h,mul_one]

theorem M_mul_C (hp : Good p) (h : Generic p X n) :
    M p X n * C p X n = C p X n * diagonal (eigen p X n) := by
  rw [← diagonalize hp h,← mul_assoc,← mul_assoc,C_mul_B hp h,one_mul]

end RamifiedSiegelSeries.Gunji.Trivial

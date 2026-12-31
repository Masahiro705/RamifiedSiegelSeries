module

public import RamifiedSiegelSeries.FiniteSum

/-! # Congruence fibers and weighted cancellation

The label a • S is fixed by all changes g with a(g−1) = 0.
Using this label in the original ring avoids choices of residue lifts.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

def congruence (g : Matrix (Fin n) (Fin n) R) (S : Sym n R) : Sym n R :=
  ⟨g*S.val*gᵀ, by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, S.property.eq, Matrix.mul_assoc]⟩

def Invariant (π : R) (c : ℕ) (W : Sym n R → ℂ) : Prop :=
  ∀ g : Matrix (Fin n) (Fin n) R, IsUnit g →
    (∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) R) i j) →
    ∀ S, W (congruence g S) = W S

theorem congruence_injective {g : Matrix (Fin n) (Fin n) R} (hg : IsUnit g) :
    Function.Injective (congruence g) := by
  intro S T h
  have h' : g*S.val*gᵀ = g*T.val*gᵀ := congrArg Subtype.val h
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at h'
  have h'' := congrArg Matrix.transpose (hg.mul_left_cancel h')
  rw [transpose_mul, transpose_mul, transpose_transpose, S.property.eq, T.property.eq] at h''
  exact Subtype.ext (hg.mul_left_cancel h'')

theorem fixed_label {a z : R} (haz : a*z = 0) (g : Matrix (Fin n) (Fin n) R)
    (hg : ∀ i j, z ∣ g i j - (1 : Matrix (Fin n) (Fin n) R) i j) (S : Sym n R) :
    a • (congruence g S).val = a • S.val := by
  have he : a • g = a • (1 : Matrix (Fin n) (Fin n) R) := by
    ext i j
    obtain ⟨d, hd⟩ := hg i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← sub_eq_zero, ← mul_sub, hd, ← mul_assoc, haz, zero_mul]
  have ht := congrArg Matrix.transpose he
  rw [transpose_smul, transpose_smul, transpose_one] at ht
  change a • (g*S.val*gᵀ) = _
  rw [← Matrix.smul_mul, ← Matrix.smul_mul, he, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, ← Matrix.mul_smul, ht, Matrix.mul_smul, Matrix.mul_one]

variable [Fintype R] [DecidableEq R]

def fiber (a : R) (B : Matrix (Fin n) (Fin n) R)
    (ψ : AddChar R ℂ) (C : Matrix (Fin n) (Fin n) R) (W : Sym n R → ℂ) : ℂ :=
  ∑ S : Sym n R, if a • S.val = B then W S * ψ (-pair C S.val) else 0

theorem fiber_cancel {a z : R} {B g : Matrix (Fin n) (Fin n) R}
    {ψ : AddChar R ℂ} {C : Matrix (Fin n) (Fin n) R} {W : Sym n R → ℂ}
    (hg : IsUnit g) (hd : ∀ i j, z ∣ g i j - (1 : Matrix (Fin n) (Fin n) R) i j)
    (haz : a*z = 0) (hw : ∀ S, W (congruence g S) = W S)
    {x : R} (hx : ψ x ≠ 1)
    (hp : ∀ S : Sym n R, a • S.val = B → -pair C (congruence g S).val = x + -pair C S.val) :
    fiber a B ψ C W = 0 := by
  have hs : ψ x * fiber a B ψ C W = fiber a B ψ C W := by
    unfold fiber
    rw [mul_sum]
    refine Fintype.sum_equiv
      (Equiv.ofBijective (congruence g) (Finite.injective_iff_bijective.mp
        (congruence_injective hg))) _ _ fun S => ?_
    rw [Equiv.ofBijective_apply, fixed_label haz g hd]
    split
    · rename_i h
      rw [hw, hp S h, ψ.map_add_eq_mul, mul_left_comm]
    · rw [mul_zero]
  exact (mul_eq_zero.mp (show (ψ x-1)*fiber a B ψ C W = 0 by
    rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr hx)

theorem weightedSum_eq_zeroFiber {π a : R} {ψ : AddChar R ℂ}
    {C : Matrix (Fin n) (Fin n) R} {W : Sym n R → ℂ}
    (ha : ∀ x : R, a*x = 0 ↔ π ∣ x)
    (h : ∀ B : Matrix (Fin n) (Fin n) R, B ≠ 0 → fiber a B ψ C W = 0) :
    weightedSum ψ C W = zeroFiber π ψ C W := by
  classical
  have hS : (∑ B : Matrix (Fin n) (Fin n) R, fiber a B ψ C W) = weightedSum ψ C W := by
    unfold fiber weightedSum
    rw [sum_comm]
    simp
  rw [← hS, sum_eq_single 0 (fun B _ hb => h B hb) (by simp)]
  unfold fiber zeroFiber
  refine sum_congr rfl fun S _ => ?_
  have he : a • S.val = 0 ↔ ∀ i j, π ∣ S.val i j := by
    constructor
    · intro h' i j
      exact (ha _).mp (congrArg (fun A : Matrix (Fin n) (Fin n) R => A i j) h')
    · intro h'
      exact Matrix.ext fun i j => (ha _).mpr (h' i j)
  simp only [he]

end RamifiedSiegelSeries.Local

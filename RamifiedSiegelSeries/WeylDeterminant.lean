module

public import RamifiedSiegelSeries.WeylEvaluation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The quadratic character on a Weyl stabilizer

Let E be an idempotent and H its complement. On the residue ring the
stabilizer equations are gE = Ea and Hg = Hd. Their determinant consequence
is det(g) det(d) = det(E+Hd)². This avoids any choice of block coordinates.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {R : Type*} [CommRing R]
    {E H a d g X : Matrix (Fin n) (Fin n) R}

theorem det_projection_comm (e : E + H = 1) (X : Matrix (Fin n) (Fin n) R) :
    (X * E + H).det = (E * X + H).det := by
  have h (Y : Matrix (Fin n) (Fin n) R) : Y - E + 1 = Y + H := by
    rw [← e, ← add_assoc, sub_add_cancel]
  have he := det_mul_add_one_comm (X-1) E
  rwa [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h, h] at he

theorem det_projection_factor (e : E + H = 1) (he : E*E = E)
    (hz : H * X * E = 0) :
    X.det = (E + H*X).det * (X*E + H).det := by
  have h0 : E * H = 0 := by
    have hw := congrArg (fun M => E * M) e
    simp only [Matrix.mul_add, he, Matrix.mul_one] at hw
    exact add_left_cancel (hw.trans (add_zero E).symm)
  have h1 : H * X * H = H * X := by
    have hw := congrArg (fun M => H * X * M) e
    simpa only [Matrix.mul_add, hz, zero_add, Matrix.mul_one] using hw
  rw [det_projection_comm e, ← det_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc, he, h0, ← Matrix.mul_assoc, hz, Matrix.zero_mul, h1, add_zero,
    zero_add, ← Matrix.add_mul, e, Matrix.one_mul]

theorem det_weyl_relation (e : E + H = 1) (he : E*E = E)
    (hs : Eᵀ = E) (hs' : Hᵀ = H) (had : a*dᵀ = 1)
    (h₁ : g * E = E * a) (h₂ : H * g = H * d) :
    g.det * d.det = (E+H*d).det ^ 2 := by
  have h0 : H * E = 0 := by
    have hw := congrArg (fun M => M * E) e
    simp only [Matrix.add_mul, he, Matrix.one_mul] at hw
    exact add_left_cancel (hw.trans (add_zero E).symm)
  have h0' : E * H = 0 := by rw [← hs', ← hs, ← transpose_mul, h0, transpose_zero]
  have hH : H * H = H := by
    simpa only [Matrix.add_mul, h0', zero_add, Matrix.one_mul] using
      congrArg (fun M => M * H) e
  have hg : H * g * E = 0 := by
    rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  have hD : H * d * E = 0 := by rw [← h₂, hg]
  have ha : E * a * E = E * a := by rw [← h₁, Matrix.mul_assoc, he]
  have ha' : E * a * H = 0 := by rw [← h₁, Matrix.mul_assoc, h0', Matrix.mul_zero]
  have hdet : (E*a+H).det * (d*E+H).det = 1 := by
    have ht : (d*E+H).det = (E*dᵀ+H).det := by
      rw [← det_transpose (d*E+H), transpose_add, transpose_mul, hs, hs']
    rw [ht, ← det_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc, ha, Matrix.mul_assoc, had, Matrix.mul_one, ha',
      ← Matrix.mul_assoc, h0, Matrix.zero_mul, hH, add_zero, zero_add, e, det_one]
  rw [det_projection_factor e he hg, det_projection_factor e he hD, h₁, h₂,
    mul_mul_mul_comm, hdet, mul_one, sq]

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.GlobalCompareFrame
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The minors of a graph with prime denominator

Let B be symmetric, 0 ≤ Bᵢⱼ < p and B₀₀ ≠ 0. If C has determinant p and
C B = p D over the integers, then (C,D) is primitive: its minors contain
both p and B₀₀. Factoring the minors through (p I,B) controls their size.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SharpLower
open Matrix Comparison

variable {n : ℕ}

def replaced (i j : Fin n) : Choice n :=
  Function.update Sum.inl i (Sum.inr j)

private theorem minor_col (C D : Sq n) (i j : Fin n) :
    ((fromCols C D).submatrix id (replaced i j)).det = (C.adjugate * D) i j := by
  change _ = (C.adjugate *ᵥ D.col j) i
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  congr 1
  ext a b
  by_cases hb : b = i
  · subst b
    simp [replaced]
  · simp [replaced,hb]

def permCount (n : ℕ) : ℤ := Fintype.card (Equiv.Perm (Fin n))

private theorem det_bound (A : Sq n) {p : ℤ} (_hp : 0 < p) (h : ∀ i j, |A i j| ≤ p) :
    |A.det| ≤ permCount n * p ^ n := by
  rw [det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hb (σ : Equiv.Perm (Fin n)) :
      |(Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i| ≤ p^n := by
    have he : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with e|e <;> rw [e] <;> simp
    rw [abs_mul, he, one_mul, Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun i => |A (σ i) i|) (g := fun _ => p)
      (fun _ _ => abs_nonneg _) (fun i _ => h _ _)
  apply (Finset.sum_le_sum (fun σ _ => hb σ)).trans
  simp [permCount]

private theorem minors_bound (C D B : Sq n) {p : ℤ} (hp : 0 < p)
    (hc : C.det = p) (he : C * B = p • D) (hb : ∀ i j, |B i j| ≤ p) (u : Choice n) :
    |((fromCols C D).submatrix id u).det| ≤ permCount n * p := by
  let A := fromCols (p • (1 : Sq n)) B
  have hA : C * A = p • fromCols C D := by
    unfold A
    rw [mul_fromCols, he, Matrix.mul_smul, Matrix.mul_one]
    ext i (j|j) <;> rfl
  have hd : C * A.submatrix id u = p • ((fromCols C D).submatrix id u) := by
    rw [show C * A.submatrix id u = (C * A).submatrix id u from by
      ext i j; simp [Matrix.mul_apply], hA]
    rfl
  have hh := congrArg Matrix.det hd
  rw [det_mul, hc, det_smul, Fintype.card_fin] at hh
  have ha : ∀ i j, |A.submatrix id u i j| ≤ p := by
    intro i j
    change |A i (u j)| ≤ p
    cases u j with
    | inl k =>
      change |p * (1 : Sq n) i k| ≤ p
      rw [Matrix.one_apply]
      split <;> simp [abs_of_pos hp,hp.le]
    | inr k => exact hb i k
  apply le_of_mul_le_mul_left _ (pow_pos hp n)
  rw [← abs_of_pos (pow_pos hp n), ← abs_mul, ← hh,
    abs_mul, abs_of_pos hp, abs_of_pos (pow_pos hp n)]
  exact (mul_le_mul_of_nonneg_left (det_bound _ hp ha) hp.le).trans_eq (by ring)

private theorem primitive (p : Nat.Primes) {d b : ℤ} (hd : 0 < d)
    (hp : d ∣ p.val) (hb : d ∣ b) (h0 : 0 < b) (h1 : b < p.val) : d = 1 := by
  have hdp : d.toNat ∣ p.val := by
    apply Int.natCast_dvd_natCast.mp
    rwa [Int.toNat_of_nonneg hd.le]
  rcases p.property.eq_one_or_self_of_dvd _ hdp with h|h
  · omega
  · have : d ≤ b := Int.le_of_dvd h0 hb
    omega

theorem realize {n : ℕ} (p : Nat.Primes) (C D B : Sq (n+1))
    (hc : C.det = p.val) (he : C * B = (p.val : ℤ) • D)
    (hs : Bᵀ = B) (hb : ∀ i j, |B i j| ≤ (p.val : ℤ))
    (h0 : 0 < B 0 0) (h1 : B 0 0 < (p.val : ℤ)) :
    ∃ v : oriented (n+1), v.val Sum.inl = (p.val : ℤ) ∧
      (∀ i j, v.val (replaced i j) = B i j) ∧
      ∀ u, |v.val u| ≤ permCount (n+1) * (p.val : ℤ) := by
  have hp : (0:ℤ) < p.val := by exact_mod_cast p.property.pos
  have hcr : C.adjugate * D = B := by
    have eq := congrArg (fun X => C.adjugate * X) he
    simp only [← Matrix.mul_assoc, adjugate_mul, hc, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul] at eq
    exact smul_right_injective _ hp.ne' eq.symm
  have hcD : D * Cᵀ = C * Dᵀ := by
    apply smul_right_injective (Sq (n+1)) hp.ne'
    dsimp only
    rw [← Matrix.smul_mul, ← he, Matrix.mul_assoc,
      ← Matrix.mul_smul, ← transpose_smul, ← he, transpose_mul, hs]
  have hiso : (fromCols C D) * J _ ℤ * (fromCols C D)ᵀ = (0 : Sq (n+1)) := by
    simp [J, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, hcD]
  have hscale : fromCols C D * fromRows C.adjugate (0 : Sq (n+1)) =
      (p.val : ℤ) • (1 : Sq (n+1)) := by
    simp [fromCols_mul_fromRows, mul_adjugate, hc]
  obtain ⟨T,g,hg,ht⟩ := saturate _ _ hp.ne' hscale hiso
  have hminor (u : Choice (n+1)) :
      ((fromCols C D).submatrix id u).det = T.det * plucker g u := by
    rw [hg,plucker,← det_mul]
    congr 1
  have hm : (p.val : ℤ) = T.det * plucker g Sum.inl := hc.symm.trans (hminor Sum.inl)
  have hr (i j : Fin (n+1)) : B i j = T.det * plucker g (replaced i j) := by
    rw [← hminor,minor_col,hcr]
  have hT := primitive p ht ⟨_,hm⟩ ⟨_,hr 0 0⟩ h0 h1
  simp only [hT, one_mul] at hm hr hminor
  refine ⟨⟨_,g,rfl⟩, hm.symm, fun i j => (hr i j).symm, fun u => ?_⟩
  change |plucker g u| ≤ _
  rw [← hminor]
  exact minors_bound C D B hp hc he hb u

end RamifiedSiegelSeries.Spherical.SharpLower

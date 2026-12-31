module

public import RamifiedSiegelSeries.Adjacency

/-!
# Uniqueness from the finite Hecke operator and Fricke symmetry

After clearing common denominators, take the first potentially nonzero
coefficient of a difference. Reflection kills the initial row away from
its last entry. Normalization kills that entry. A commuting matrix with
zero initial row vanishes. No irreducibility theorem is required.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Polynomial Finset

variable {m n : ℕ} {q : ℝ} {ε : ℂ}

def columnCommutes (q : ℝ) (ε : ℂ) (A : Square n) : Prop :=
  ∀ j, adjacency q ε n (A *ᵥ Pi.single j 1) = A *ᵥ adjacency q ε n (Pi.single j 1)

theorem columnCommutes.sub_smul {A B : Square n} (ha : columnCommutes q ε A)
    (hb : columnCommutes q ε B) (c : ℂ) : columnCommutes q ε (c • (A-B)) := by
  intro j
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    map_smul, map_sub, ha j,hb j]

def evalMatrix (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]) (z : ℂ) : Square n :=
  Matrix.of fun i j => (P i j).eval z

private def coefficient (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]) (k : ℕ) : Square n :=
  Matrix.of fun i j => (P i j).coeff k

private theorem coefficient_commutes (hm : 1 < m) (hq : 1 < q)
    (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X])
    (hc : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      Full.Regular q ((((m:ℂ)^(-s))^2)⁻¹*q/(q:ℂ)^n) n →
      columnCommutes q ε (evalMatrix P ((m:ℂ)^(-s)))) (k : ℕ) :
    columnCommutes q ε (coefficient P k) := by
  intro j
  funext i
  let a := ((q:ℂ)^i.val-1) * ε
  let b := ((q:ℂ)^n-(q:ℂ)^i.val) * (q:ℂ)
  let l : Fin (n+1) := ⟨i.val-1, by omega⟩
  let r : Fin (n+1) := ⟨min (i.val+1) n, by omega⟩
  let v := adjacency q ε n (Pi.single j 1)
  have e : C a * P l j + C b * P r j = ∑ t, P i t * C (v t) := by
    apply polynomial_eq_of_regular hm hq n
    intro s hs hr
    simp only [eval_add,eval_mul,eval_C,eval_finsetSum]
    have h := congrFun (hc s hs hr j) i
    rw [mulVec_single_one, adjacency_apply] at h
    exact h
  have h := congrArg (fun p : ℂ[X] => p.coeff k) e
  simp only [coeff_add,coeff_C_mul,finsetSum_coeff,coeff_mul_C] at h
  rw [mulVec_single_one, adjacency_apply]
  exact h

theorem fricke_unique (hm : 1 < m) (hq : 1 < q) (ε : ℂ)
    (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]) (c : Fin (n+1) → ℂ)
    (H : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      Full.Regular q ((((m:ℂ)^(-s))^2)⁻¹*q/(q:ℂ)^n) n →
      let z := (m:ℂ)^(-s)
      let A := evalMatrix P z
      columnCommutes q ε A ∧ A 0 (Fin.last n) = 0 ∧
      ∀ j, A 0 j = c j * z^(n-j.val) * A (Fin.last n) j.rev) : ∀ i j, P i j = 0 := by
  have he : P 0 (Fin.last n) = 0 := by
    apply polynomial_eq_of_regular hm hq n
    intro s hs hr
    rw [eval_zero]
    exact (H s hs hr).2.1
  have hF (j : Fin (n+1)) :
      P 0 j = C (c j) * (X^(n-j.val) * P (Fin.last n) j.rev) := by
    apply polynomial_eq_of_regular hm hq n
    intro s hs hr
    rw [eval_mul,eval_C,eval_mul,eval_pow,eval_X, ← mul_assoc]
    exact (H s hs hr).2.2 j
  have hh (k : ℕ) : coefficient P k = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      apply zero_of_adjacency hq
        (coefficient_commutes hm hq P (fun s hs hr => (H s hs hr).1) k)
      intro j
      change (P 0 j).coeff k = 0
      by_cases hj : j = Fin.last n
      · rw [hj,he,coeff_zero]
      have hj' : j.val < n := by
        have : j.val ≠ n := fun h => hj (Fin.ext h)
        omega
      rw [hF j, coeff_C_mul, coeff_X_pow_mul']
      split
      · have h0 := congrArg (fun A : Square n => A (Fin.last n) j.rev)
          (ih (k-(n-j.val)) (by omega))
        simp only [coefficient,Matrix.of_apply,Matrix.zero_apply] at h0
        rw [h0,mul_zero]
      · rw [mul_zero]
  intro i j
  ext k
  rw [coeff_zero]
  exact congrArg (fun A : Square n => A i j) (hh k)

end RamifiedSiegelSeries.Local

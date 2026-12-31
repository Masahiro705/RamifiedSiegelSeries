module

public import RamifiedSiegelSeries.Marked

/-! # The marked coefficient after raising one diagonal exponent

Moving the chosen index to the front while preserving the relative order
of the remaining entries permits a single application of the period-sum
difference formula. The two polynomials may contribute at the same bound.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion Polynomial
open scoped Classical

variable {m : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] [∀ k, Fintype (Level π k)]

namespace Sharp

variable {z : ℂ} (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))

include hp ht hω hz

theorem marked_step {A : Fin (m+1) → ℕ} {α : Fin (m+1) → O} {t j : Fin (m+1)}
    {E D : ℕ} {x y : ℂ}
    (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ E+1) (hj : A j = E+1)
    (hl : Marked hψ ω (Function.update A j E) α (E+1) t.castSucc (D+(E+2)) x)
    (hd : Marked hψ ω (A ∘ j.succAbove) (α ∘ j.succAbove) (E+1) t D y) :
    Marked hψ ω A α (E+1) t.castSucc (D+(E+2))
      (x + Insertion.P (fixedParams hψ ω z 1) (A ∘ j.succAbove)
        (signs ω (α ∘ j.succAbove)) (E+2) *
        V (fixedParams hψ ω z 1) (r (A ∘ j.succAbove) (E+2)) (ω (algebraMap O F (-α j))) * y) := by
  let B := A ∘ j.succAbove
  let β := α ∘ j.succAbove
  let b := diagonalData π B β
  have hb (i) : IsUnit (β i) := hα _
  have hB (i) : B i ≤ E+1 := hm _
  obtain ⟨P,hP,cP,eP⟩ := hl
  obtain ⟨Q,hQ,cQ,eQ⟩ := hd
  obtain ⟨L,_,hL,cL,eL⟩ := step_degree hp ht hψ hω hz hb (hα j) hB
  refine ⟨P+Q*L,natDegree_add_le_of_degree_le hP
    (natDegree_mul_le.trans (Nat.add_le_add hQ hL.le)),?_,?_⟩
  · rw [coeff_add, coeff_mul_add_eq_of_natDegree_le hQ hL.le, cP, cQ, cL, mul_comm y]
  intro χ f hχ hw hf
  let σ : Equiv.Perm (Fin (m+1)) := (finSuccEquiv m).trans (finSuccEquiv' j).symm
  have hσ : σ 0 = j := by simp [σ]
  have hσ' (i : Fin m) : σ i.succ = j.succAbove i := by simp [σ]
  have ha : diagonalData π A α ∘ σ = Fin.cons (π^(E+1)*α j) b := by
    funext i
    cases i using Fin.cases with
    | zero => simp [diagonalData, hσ, hj]
    | succ i => rw [Function.comp_apply, hσ', Fin.cons_succ]; rfl
  have ha' : diagonalData π (Function.update A j E) α ∘ σ = Fin.cons (π^E*α j) b := by
    funext i
    cases i using Fin.cases with
    | zero => simp [diagonalData, hσ]
    | succ i =>
      rw [Function.comp_apply, hσ', Fin.cons_succ, diagonalData,
        Function.update_of_ne (j.succAbove_ne i)]
      rfl
  have hdiv (i) : b i ∣ π^(E+1) :=
    (hb i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hB i)) _)
  have hx : π^E ∣ π^(E+1)*α j - π^E*α j :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _) (dvd_mul_right _ _)
  have hg := standardSection_tame hp hχ t
  have H := periodSum_difference hp ht hψ hχ hx hdiv hf hg (E+1)
  rw [← ha, ← ha', ← periodSum_reorder hψ hχ hf.1 _ σ,
    ← periodSum_reorder hψ hχ hf.1 _ σ, eP _ _ hχ hw hf, eL _ hχ hw, eQ _ _ hχ hw hg] at H
  rw [eval_add, eval_mul, sub_eq_iff_eq_add.mp H, add_comm, mul_comm]

end Sharp
end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.TrivialTransition

/-! # Rank polynomials on diagonal indices and change of distinguished index -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion MeasureTheory
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [∀ i, Fintype (Level π i)]
    {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a : O} {z : ℂ}

def series (hψ : ConductorZero π ψ) (A : Fin m → ℕ) (α : Fin m → O) (σ Y : ℂ) :=
  coeff hψ (diagonalData π A α) (∑ i, A i) σ Y

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem diag_cons (π : O) (A : Fin m → ℕ) (α : Fin m → O) (e : ℕ) (a : O) :
    diagonalData π (Fin.cons e A) (Fin.cons a α) = Fin.cons (π^e*a) (diagonalData π A α) := by
  funext i
  cases i using Fin.cases <;> simp [diagonalData]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] in
theorem signs_cons (ω : F → ℂ) (α : Fin m → O) (a : O) :
    signs ω (Fin.cons a α) = Fin.cons (ω (algebraMap O F (-a))) (signs ω α) := by
  funext i
  cases i using Fin.cases <;> simp [signs]

theorem P_perm (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (ρ : Equiv.Perm (Fin m)) (d : ℕ) :
    Insertion.P p (A ∘ ρ) (u ∘ ρ) d = Insertion.P p A u d := by
  simp only [Insertion.P,Function.comp_apply,Equiv.sum_comp ρ A,
    Equiv.prod_comp ρ (fun i => if (d-A i)%2 = 1 then p.g*u i else 1)]

theorem r_perm (A : Fin m → ℕ) (ρ : Equiv.Perm (Fin m)) (d : ℕ) :
    r (A ∘ ρ) d = r A d :=
  Equiv.sum_comp ρ (fun i => if (d-A i)%2=1 then (1 : ℕ) else 0)

theorem step_perm (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (ρ : Equiv.Perm (Fin m))
    (v : ℂ) (e : ℕ) :
    stepCoefficient p (u ∘ ρ) v (A ∘ ρ) e = stepCoefficient p u v A e := by
  simp only [stepCoefficient,P_perm,r_perm]

theorem cons_all {B : Type*} {P : B → Prop} {b : B} {β : Fin m → B}
    (hb : P b) (hβ : ∀ i, P (β i)) : ∀ i, P ((Fin.cons b β : Fin (m+1) → B) i) := by
  intro i
  cases i using Fin.cases
  · exact hb
  · rename_i i; simpa using hβ i

theorem bound_sum (A : Fin m → ℕ) (i : Fin m) : A i ≤ ∑ j, A j :=
  single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (mem_univ i)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem diag_bound (π : O) (hα : ∀ i, IsUnit (α i)) (hA : ∀ i, A i ≤ e) (i : Fin m) :
    diagonalData π A α i ∣ π^e :=
  (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hA i)) _)

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hπ : ω (algebraMap O F π) = 1) (hz : z^2 = (Nat.card (Level π 1) : ℂ))

include hp ht

theorem series_level (hα : ∀ i, IsUnit (α i)) (hA : ∀ i, A i ≤ e) (σ Y : ℂ) :
    series hψ A α σ Y = coeff hψ (diagonalData π A α) e σ Y := by
  exact (coeff_lower hp ht hψ (diag_bound π hα (bound_sum A)) (le_max_left _ e) σ Y).symm.trans
    (coeff_lower hp ht hψ (diag_bound π hα hA) (le_max_right _ _) σ Y)

include hω hsq

theorem series_perm (A : Fin m → ℕ) (α : Fin m → O) (ρ : Equiv.Perm (Fin m)) (σ Y : ℂ) :
    series hψ A α σ Y = series hψ (A ∘ ρ) (α ∘ ρ) σ Y := by
  rw [series,series,coeff_perm hp ht hψ hω hsq _ ρ,show (∑ i, (A ∘ ρ) i) = ∑ i, A i from
    Equiv.sum_comp ρ A]
  rfl

omit hp ht hω hsq in
theorem cons_swap {B : Type*} (a b : B) (u : Fin m → B) :
    (Fin.cons a (Fin.cons b u) : Fin (m+2) → B) ∘ Equiv.swap 0 (Fin.succ 0) =
      Fin.cons b (Fin.cons a u) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    cases j using Fin.cases with
    | zero => simp
    | succ j => rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))]
                simp

theorem series_swap (A : Fin m → ℕ) (α : Fin m → O) (a b : O) (e d : ℕ) (σ Y : ℂ) :
    series hψ (Fin.cons e (Fin.cons d A)) (Fin.cons a (Fin.cons b α)) σ Y =
      series hψ (Fin.cons d (Fin.cons e A)) (Fin.cons b (Fin.cons a α)) σ Y := by
  rw [series_perm hp ht hψ hω hsq _ _ (Equiv.swap 0 (Fin.succ 0)),cons_swap,cons_swap]

include hπ hz

theorem series_step (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e+1) (σ Y : ℂ) :
    series hψ (Fin.cons (e+1) A) (Fin.cons a α) σ Y -
      series hψ (Fin.cons e A) (Fin.cons a α) σ Y =
    oneStepCoeff (seriesParams hψ ω z σ) A (signs ω α) (ω (algebraMap O F (-a))) e *
      Y * series hψ A α σ Y := by
  have hc := cons_all ha hα
  have h₁ : ∀ i, (Fin.cons (e+1) A : Fin (m+1) → ℕ) i ≤ e+1 :=
    cons_all (P := (· ≤ e+1)) le_rfl hA
  have h₂ : ∀ i, (Fin.cons e A : Fin (m+1) → ℕ) i ≤ e+1 :=
    cons_all (P := (· ≤ e+1)) (Nat.le_succ _) hA
  rw [series_level hp ht hψ hc h₁,series_level hp ht hψ hc h₂,series_level hp ht hψ hα hA,
    diag_cons,diag_cons]
  exact coeff_step hp ht hψ hω hsq hπ hz hα ha hA σ Y

theorem series_unit (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (σ Y : ℂ) :
    series hψ (Fin.cons 0 (0 : Fin m → ℕ)) (Fin.cons a α) σ Y =
      (1 + unitFactor (seriesParams hψ ω z σ) (signs ω α) (ω (algebraMap O F (-a))) * Y) *
        series hψ 0 α σ Y := by
  have he : diagonalData π (0 : Fin m → ℕ) α = α := by funext; simp [diagonalData]
  simp only [series,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,sum_const_zero,
    zero_add,diag_cons,he,pow_zero,one_mul]
  exact coeff_unit hp ht hψ hω hπ hα ha hz hsq σ Y

end RamifiedSiegelSeries.Local.Trivial

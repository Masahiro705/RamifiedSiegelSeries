module

public import RamifiedSiegelSeries.UnitProduct
public import RamifiedSiegelSeries.SharpDegree

/-! # Recursion on the sum of all valuations

All ranks are evaluated at once, with Y marking n−t. No isometry
classification or partition expansion is required for this recursion.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion
open scoped Classical

variable {n m : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] {p : Params}

/-- Use the last index at which the maximum is attained. -/
def largest (A : Fin (m+1) → ℕ) : Fin (m+1) :=
  (univ.filter fun i => ∀ j, A j ≤ A i).max' (by
    obtain ⟨i,_,hi⟩ := exists_max_image univ A univ_nonempty
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun j => hi j (mem_univ _)⟩⟩)

theorem le_largest (A : Fin (m+1) → ℕ) (j : Fin (m+1)) : A j ≤ A (largest A) := by
  unfold largest
  exact (mem_filter.mp (max'_mem (univ.filter fun i => ∀ j, A j ≤ A i) _)).2 j

def omitAt {D : Type*} (i : Fin (m+1)) (v : Fin (m+1) → D) : Fin m → D :=
  Fin.tail (v ∘ Equiv.swap 0 i)

theorem omitAt_sum (A : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    (∑ j, A j) = A i + ∑ j, omitAt i A j := by
  rw [← Equiv.sum_comp (Equiv.swap 0 i) A,Fin.sum_univ_succ,Equiv.swap_apply_left]
  rfl

/-- Arithmetic on the valuation and sign vectors. The depth bound
is a fuel parameter, for which the sum of the valuations suffices. -/
noncomputable def evaluateRanks (p : Params) (Y : ℂ) :
    ℕ → {n : ℕ} → (Fin n → ℕ) → (Fin n → ℂ) → ℂ
  | 0, _, _, u => unitProduct p u Y
  | _+1, 0, _, u => unitProduct p u Y
  | fuel+1, _+1, A, u =>
    let i := largest A
    if A i = 0 then unitProduct p u Y else
    let B := omitAt i A
    let v := omitAt i u
    let d := A i - 1
    evaluateRanks p Y fuel (Fin.cons d B) (Fin.cons (u i) v) +
      oneStepCoeff p B v (u i) d * Y * evaluateRanks p Y fuel B v

variable [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)

include hp ht hχ hq hg hpi

theorem generator_step {B : Fin m → ℕ} {β : Fin m → O} {a : O} {e : ℕ}
    (hb : ∀ i, IsUnit (β i)) (ha : IsUnit a) (hm : ∀ i, B i ≤ e+1) (Y : ℂ) :
    periodSum hψ (raiseForm π B β a (e+1)) (generator π χ Y (m+1)) (e+2) =
    periodSum hψ (raiseForm π B β a e) (generator π χ Y (m+1)) (e+2) +
      oneStepCoeff p B (signs χ β) (χ (algebraMap O F (-a))) e * Y *
        periodSum hψ (diagonal (diagonalData π B β)) (generator π χ Y m) (e+2) := by
  let b := diagonalData π B β
  let ρ := residue π (e+2)
  have hd : π^e ∣ π^(e+1)*a - π^e*a :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _) (dvd_mul_right _ _)
  have hh (i : Fin m) : b i ∣ π^(e+1) :=
    (hb i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hm i)) _)
  have hr (d : O) : reduceMatrix π (e+2) (diagonal (Fin.cons d b)) =
      diagonal (Fin.cons (ρ d) (ρ ∘ b)) := by
    rw [reduceMatrix, diagonal_map (map_zero _)]
    congr 1
    funext i
    cases i using Fin.cases <;> simp [ρ]
  have hr' : reduceMatrix π (e+2) (diagonal b) = diagonal (ρ ∘ b) := diagonal_map (map_zero ρ)
  have hm' : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have ht' : IsUnit (2 : Level π (e+2)) := by simpa only [map_ofNat] using ht.map ρ
  rw [add_comm (periodSum _ _ _ _),← sub_eq_iff_eq_add,← levelDifference_one_step hp ht hψ hχ hq hg hpi hb ha hm]
  unfold periodSum raiseForm
  rw [hr,hr,hr']
  have he : levelDifference hψ χ b (π^e*a) (π^(e+1)*a) (e+2) * Y =
      differenceFactor (hψ.level (e+2)) (ρ ∘ b) (ρ (π^e*a)) (ρ (π^(e+1)*a))
        (fun x => pivotValue π χ (e+2) x * Y) := by
    simp only [levelDifference,differenceFactor,ρ,sum_mul,mul_assoc]
  rw [he]
  apply weightedSum_difference (hψ.primitive hm' (e+1)) ht' _ _ _ _
    (level_separation hp hd hh) ((generator_ramified hp hχ Y _).border_shear hp hχ _)
  intro x hx S
  rw [generator_weight hp ht hχ,ite_eq_right hx]

theorem generator_base {A : Fin m → ℕ} {α : Fin m → O} {h : ℕ}
    (hα : ∀ i, IsUnit (α i)) (hA : ∀ i, A i = 0) (Y : ℂ) :
    periodSum hψ (diagonal (diagonalData π A α)) (generator π χ Y m) (h+1) =
      unitProduct p (signs χ α) Y := by
  have he : diagonalData π A α = α := by ext; simp [diagonalData,hA]
  rw [he,periodSum_diag_lower hp ht hψ (generator_ramified hp hχ Y _) (fun i => (hα i).dvd)
    (Nat.zero_le _)]
  exact periodSum_unitProduct hp ht hψ hχ hq hg hpi α hα Y

theorem periodSum_recursion (Y : ℂ) (fuel : ℕ) {A : Fin n → ℕ} {α : Fin n → O} {h : ℕ}
    (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h) (hf : (∑ i, A i) ≤ fuel) :
    periodSum hψ (diagonal (diagonalData π A α)) (generator π χ Y n) (h+1) =
      evaluateRanks p Y fuel A (signs χ α) := by
  induction fuel generalizing n h with
  | zero =>
    rw [evaluateRanks]
    exact generator_base hp ht hψ hχ hq hg hpi hα
      (fun i => Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hf)) _
  | succ fuel ih =>
    cases n with
    | zero =>
      rw [evaluateRanks]
      exact generator_base hp ht hψ hχ hq hg hpi hα (fun i => Fin.elim0 i) _
    | succ n =>
      rw [evaluateRanks]
      dsimp only
      let i := largest A
      split
      · rename_i hz
        exact generator_base hp ht hψ hχ hq hg hpi hα
          (fun j => Nat.eq_zero_of_le_zero ((le_largest A j).trans_eq hz)) _
      rename_i hi
      let d := A i - 1
      have hd : A i = d+1 := by unfold d i; omega
      let B := omitAt i A
      let β := omitAt i α
      have hB (j) : B j ≤ d+1 := (le_largest A _).trans_eq hd
      have hb (j) : IsUnit (β j) := hα _
      have hx (j) : diagonalData π A α j ∣ π^(d+1) :=
        (hα j).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π ((le_largest A j).trans_eq hd)) _)
      have he : diagonal (diagonalData π A α ∘ Equiv.swap 0 i) = raiseForm π B β (α i) (d+1) := by
        unfold raiseForm
        congr 1
        funext j
        cases j using Fin.cases with
        | zero => simp only [Function.comp_apply,Equiv.swap_apply_left,diagonalData,hd,Fin.cons_zero]
        | succ j => rw [Fin.cons_succ]; rfl
      have he' : raiseForm π B β (α i) d =
          diagonal (diagonalData π (Fin.cons d B) (Fin.cons (α i) β)) := by
        unfold raiseForm
        congr 1
        funext j
        cases j using Fin.cases <;> simp [diagonalData]
      have hw : signs χ (Fin.cons (α i) β) =
          Fin.cons (χ (algebraMap O F (-α i))) (signs χ β) := by
        ext j
        cases j using Fin.cases <;> simp [signs]
      rw [omitAt_sum A i,hd] at hf
      have H₀ := ih (A := Fin.cons d B) (α := Fin.cons (α i) β) (h := d+1)
        (by intro j; cases j using Fin.cases <;> simp [hα,hb])
        (by intro j; cases j using Fin.cases <;> simp [hB])
        (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,B]; omega)
      have H₁ := ih hb hB (by unfold B; omega)
      rw [periodSum_diag_lower hp ht hψ (generator_ramified hp hχ Y _) hx (hd ▸ hm i : d+1 ≤ h),
        periodSum_reorder hψ hχ (generator_ramified hp hχ Y _) _ (Equiv.swap 0 i),he,
        generator_step hp ht hψ hχ hq hg hpi hb (hα i) hB,he',H₀,H₁,hw]
      rfl

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.DegreeCancellation
public import RamifiedSiegelSeries.SharpDegree
public import RamifiedSiegelSeries.MatrixLimitReflection

/-! # Degree classification for a sorted diagonal input

The cut t is the zero-based index of the first of the n−t largest
exponents. The interval of exponents tied with this one is computed
from the input. Its length and position determine the cancellation test.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion Polynomial MeasureTheory

variable {n : ℕ}

/-- All indices in the input with the same exponent as the cut. -/
def cutBlock (a : ℕ → ℕ) (t : Fin n) : Finset ℕ :=
  (range n).filter fun i ↦ a i = a t.val

theorem cutBlock_nonempty (a : ℕ → ℕ) (t : Fin n) : (cutBlock a t).Nonempty :=
  ⟨t.val,mem_filter.mpr ⟨mem_range.mpr t.isLt,rfl⟩⟩

/-- First index of the tied block, counting from zero. -/
def cutStart (a : ℕ → ℕ) (t : Fin n) : ℕ :=
  (cutBlock a t).min' (cutBlock_nonempty a t)

/-- Length of the interval from the first tie to the last, inclusive. -/
def cutLength (a : ℕ → ℕ) (t : Fin n) : ℕ :=
  (cutBlock a t).max' (cutBlock_nonempty a t) + 1 - cutStart a t

theorem cutBlock_spec (a : ℕ → ℕ) (t : Fin n)
    (ha : ∀ i j, i ≤ j → j < n → a i ≤ a j) :
    let b := cutStart a t
    let d := cutLength a t
    b ≤ t.val ∧ t.val < b+d ∧ b+d ≤ n ∧
      ∀ i < n, a i = a t.val ↔ b ≤ i ∧ i < b+d := by
  let s := cutBlock a t
  let h : s.Nonempty := cutBlock_nonempty a t
  have ht : t.val ∈ s := mem_filter.mpr ⟨mem_range.mpr t.isLt,rfl⟩
  have hlo := s.min'_le t.val ht
  have hhi := s.le_max' t.val ht
  have hl := (mem_filter.mp (s.min'_mem h)).2
  obtain ⟨hn,hr⟩ := mem_filter.mp (s.max'_mem h)
  replace hn := mem_range.mp hn
  dsimp only [cutLength, cutStart]
  rw [Nat.add_sub_of_le (show s.min' h ≤ s.max' h + 1 by omega)]
  refine ⟨hlo, Nat.lt_succ_of_le hhi, hn, ?_⟩
  intro i hi
  constructor
  · intro he
    have hm : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi,he⟩
    exact ⟨s.min'_le _ hm, Nat.lt_succ_of_le (s.le_max' _ hm)⟩
  · rintro ⟨h₁,h₂⟩
    exact le_antisymm ((ha _ _ (Nat.le_of_lt_succ h₂) hn).trans_eq hr)
      (hl.symm.trans_le (ha _ _ h₁ hi))

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F]

/-- Theorems 2.5 and 2.16 for the local integral. One polynomial represents
the series for every σ, is divisible by X^(n−t), and has degree strictly
below the upper bound exactly in the two cases of the cancellation test. -/
theorem siegel_degree_classification [Finite (Level π 1)]
    [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (a : ℕ → ℕ) (u : ℕ → O)
    (hα : ∀ i < n, IsUnit (u i))
    (ha : ∀ i j, i ≤ j → j < n → a i ≤ a j) (t : Fin n) :
    let b := cutStart a t
    let d := cutLength a t
    let D := top (fun i : Fin n ↦ a i.val) t.val
    ∃ P : ℂ[X], P.natDegree ≤ D ∧ X^(n-t.val) ∣ P ∧
      (P.natDegree < D ↔
        Cancellation.criterion (fun l ↦ ω (algebraMap O F (-u (b+l))))
          (Peak.count a (a t.val) b) d (b+d-t.val)) ∧
      ∀ σ : ℂ, uncenteredSeries π μ ψ
        (diagonal (diagonalData π (fun i ↦ a i.val) (fun i ↦ u i.val))) ω σ t.castSucc =
          P.eval ((Nat.card (Level π 1) : ℂ) ^ (-σ)) := by
  intro b d D
  obtain ⟨hb,hcut,hn,hblock⟩ := cutBlock_spec a t ha
  obtain ⟨P,hP,hiff,hval⟩ := uncenteredSeries_coeff_zero_iff (t := t.castSucc)
    hl hv hp ht hψ hω a u hα ha hb hcut hn hblock
  let A := fun i : Fin n ↦ a i.val
  let v := fun i : Fin n ↦ u i.val
  have hass (i : Fin n) : Associated (diagonalData π A v i) (π^A i) :=
    associated_mul_unit_left _ _ (hα i.val i.isLt)
  obtain ⟨Q,_,hdiv,hQ⟩ := uncenteredSeries_sharp hl hv hp ht hψ hω hass
    (fun _ j hij ↦ ha _ _ hij j.isLt) t.castSucc
  have hq : 1 < Nat.card (Level π 1) := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have he : Q = P := polynomial_eq_of_halfplane hq n fun σ _ ↦ (hQ σ).symm.trans (hval σ)
  have hpos : 0 < D := sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨t,mem_univ _,by simp⟩
  refine ⟨P,hP,he ▸ hdiv,?_,hval⟩
  refine Iff.trans ?_ hiff
  refine ⟨coeff_eq_zero_of_natDegree_lt, fun hz ↦ lt_of_le_of_ne hP ?_⟩
  intro h
  change P.coeff D = 0 at hz
  rw [← h, coeff_natDegree, leadingCoeff_eq_zero] at hz
  rw [hz,natDegree_zero] at h
  exact hpos.ne h

end RamifiedSiegelSeries.Local

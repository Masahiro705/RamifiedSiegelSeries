module

public import RamifiedSiegelSeries.Valency
public import RamifiedSiegelSeries.ValencySeries

/-! # Hypergeometric formulas for the cardinality of an actual rank locus -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset AtInfinity
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {m i j k t l : ℕ} {X : Submodule K V}
    [Fintype V] [Fintype K]

local notation "q" => (Fintype.card K : ℂ)

def prefactor (Q : ℂ) (m i j k : ℕ) :=
  Q ^ (k * (2*m-i-(j-k)) - ∑ a ∈ range k, a) * gaussian Q i k

/-- Equation (11.4), including the precise range of the summation variable. -/
theorem multiplicity_sum (h : SplitOdd B m) (hx : X ∈ planes B i)
    (hk : k ≤ min i j) :
    (multiplicity B X j k : ℂ) = prefactor q m i j k *
      ∑ t ∈ Icc (j-k-(m-i)) (min (i-k) (j-k)), term q (i-k) (m-i) (j-k) t := by
  rw [multiplicity_product h hx hk,mul_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨_,h'⟩ := mem_Icc.mp ht
  rw [valency,term,prefactor,show 2*m-i-t-(j-k-t) = 2*m-i-(j-k) by omega,pow_add]
  ring

/-- Equations (12.1) and (12.2). The origin j-k-(m-i) uses natural subtraction. -/
theorem multiplicity_phi32 (h : SplitOdd B m) (hx : X ∈ planes B i)
    (hj : j ≤ m) (hk : k ≤ min i j) :
    (multiplicity B X j k : ℂ) = prefactor q m i j k *
      (term q (i-k) (m-i) (j-k) (j-k-(m-i)) * phi32 q (i-k) (m-i) (j-k)) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  have H := valency_series hq (A := i-k) (M := m-i) (s := j-k) (by omega)
  rw [Complex.ofReal_natCast] at H
  rw [multiplicity_sum h hx hk,H]

/-- Equation (12.3), expanding backwards from maximal intersection. -/
theorem multiplicity_phi31 (h : SplitOdd B m) (hx : X ∈ planes B i)
    (hj : j ≤ i) (hk : k ≤ j) :
    (multiplicity B X j k : ℂ) = prefactor q m i j k *
      (gaussian q (i-k) (j-k) * phi31 q (i-k) (m-i) (j-k)) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  have H := valency_series_reverse hq (A := i-k) (M := m-i) (s := j-k) (by omega)
  rw [Complex.ofReal_natCast] at H
  rw [multiplicity_sum h hx (by omega : k ≤ min i j),H]

end RamifiedSiegelSeries.FiniteFourier

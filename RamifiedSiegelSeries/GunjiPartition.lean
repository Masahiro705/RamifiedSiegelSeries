module

public import RamifiedSiegelSeries.GunjiEquation
public import RamifiedSiegelSeries.PartitionCoefficients

/-!
# The local coefficient as the zeroth completed Gunji component

The last standard section has coefficient one. The completed equation at
that index determines the entire local scalar, so the resulting equation
can be written exclusively with finite partition sums.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Matrix Finset Filter MeasureTheory
open scoped Topology

variable {n : ℕ}

theorem Gunji.completed_last (q X χ β : ℂ) (v : CVec n) :
    Gunji.completed q X χ β v (Fin.last n) =
      Gunji.gamma q X β n * v (Fin.last n) := by
  rw [Gunji.completed,Matrix.mulVec,dotProduct,sum_eq_single (Fin.last n)]
  · rw [Gunji.B_diag,one_mul,Fin.val_last]
  · intro i _ hi
    simp [Gunji.B,Gunji.tri,Gunji.b,hi]
  · simp

namespace Local
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β z : ℂ} {ψ : AddChar F ℂ} {T : Matrix (Fin n) (Fin n) O}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ)) (hn : 0 < n)
    (hψ : ConductorZero π ψ)

include hl hv hp ht hω hsq hβ hn hψ

theorem gunji_local_factor (hT : (T+Tᵀ).det ≠ 0) :
    let q : ℝ := Nat.card (Level π 1)
    let G := fun (t : ℂ) ↦ Gunji.completed (q:ℂ) ((q:ℂ)^(t+((n:ℂ)+1)/2)) (ω (-1)) β
      (siegelSeries π μ ψ T ω t)
    ∃ γ : ℂ → ℂ, MeromorphicOn γ Set.univ ∧
      (∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ h, PolarBound π h T →
        γ s = gammaIntegral π (h+1) μ ψ T (centered π ω n s)) ∧
      ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s, γ t = G (-t) 0 ∧ G (-t) 0 ≠ 0 ∧
        ∀ i : Fin (n+1), G t (Fin.last n) * G (-t) i.rev = G (-t) 0 * G t i := by
  intro q G
  obtain ⟨γ,hγ,hint,hg⟩ := siegel_gunji_equation hl hv hp ht hω hsq hβ hn hψ hT
  refine ⟨γ,hγ,hint,fun s ↦ ?_⟩
  filter_upwards [hg s] with t hh
  obtain ⟨hne,hgn,_,he,_⟩ := hh
  let d := Gunji.gamma (q:ℂ) ((q:ℂ)^(t+((n:ℂ)+1)/2)) β n
  have hd : G t (Fin.last n) = d := by
    unfold G
    rw [Gunji.completed_last,siegelSeries_last hl hv hp hψ hω,mul_one]
  have hw (i : Fin (n+1)) : d * G (-t) i.rev = γ t * G t i := he i
  have ha := hw (Fin.last n)
  rw [Fin.rev_last,hd,mul_comm (γ t)] at ha
  have hf : G (-t) 0 = γ t := mul_left_cancel₀ hgn ha
  rw [hf,hd]
  exact ⟨rfl,hne,hw⟩

/-- Each component is a finite sum over ranks and over depth configurations. -/
def partitionChannels (hψ : ConductorZero π ψ) (ω : F → ℂ) (z β : ℂ)
    (A : Fin n → ℕ) (α : Fin n → O) (s : ℂ) : CVec n :=
  let σ := s + ((n:ℂ)+1)/2
  let q : ℂ := Nat.card (Level π 1)
  Gunji.completed q (q^σ) (ω (-1)) β (fun j ↦
    Insertion.series (seriesParams hψ ω z σ) (A ∘ Tuple.sort A)
      (signs ω α ∘ Tuple.sort A) j.val)

variable (hz : z^2 = (Nat.card (Level π 1) : ℂ))
include hz

/-- Reflection of the full Sato–Hironaka sum in the U(p) eigenbasis.
No integral, unknown scalar or leading-coefficient assumption occurs in the identity. -/
theorem gunji_partition_equation (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i)) (s : ℂ) :
    let G := partitionChannels hψ ω z β A α
    ∀ᶠ t in 𝓝[≠] s, G (-t) 0 ≠ 0 ∧
      ∀ i : Fin (n+1), G t (Fin.last n) * G (-t) i.rev = G (-t) 0 * G t i := by
  let T := diagonal (diagonalData π A α)
  have hbound : PolarBound π (∑ i, A i) T := PolarBound.diag_of_dvd ht
    (fun i ↦ (hα i).dvd_mul_right.mp
      (mul_dvd_mul_right (pow_dvd_pow π (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))) _))
  obtain ⟨_,_,_,he⟩ := gunji_local_factor hl hv hp ht hω hsq hβ hn hψ (hbound.det_ne_zero hp.ne_zero)
  have hf (t : ℂ) : siegelSeries π μ ψ T ω t =
      fun j : Fin (n+1) ↦ Insertion.series (seriesParams hψ ω z (t+((n:ℂ)+1)/2))
        (A ∘ Tuple.sort A) (signs ω α ∘ Tuple.sort A) j.val := by
    funext j
    simpa only [uncenteredSeries,center,add_sub_cancel_right,T] using
      siegel_partition_sorted hl hv hp ht hψ hω hz A α hα (t+((n:ℂ)+1)/2) j
  filter_upwards [he s] with t hh
  simpa only [partitionChannels,Complex.ofReal_natCast,hf] using hh.2

end Local
end RamifiedSiegelSeries

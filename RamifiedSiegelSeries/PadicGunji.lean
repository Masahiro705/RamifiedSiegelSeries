module

public import RamifiedSiegelSeries.GunjiPartition
public import RamifiedSiegelSeries.GunjiSpecialization
public import RamifiedSiegelSeries.PadicScalar

/-!
# Simultaneous specialization to an arbitrary odd prime

A single pair of characters, fixed independently of the degree and the
Fourier index, realizes the coefficient formula, the partial representation
densities and the completed reflection. We take β to be the actual Gauss
sum divided by p, removing a square-root choice in the reflection.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.PadicModel
open Matrix Filter Insertion
open scoped Classical Topology

variable (p : ℕ) [Fact p.Prime]

abbrev enumeration (k : ℕ) : Fintype (Level (p : ℤ_[p]) k) :=
  @Fintype.ofFinite _ (level_finite (PadicInt.irreducible_p (p := p)).ne_zero k)

set_option maxHeartbeats 800000 in
theorem partition_density_equation (h2 : p ≠ 2) :
    letI : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
    ∃ (ψ : AddChar ℚ_[p] ℂ) (ω : ℚ_[p] → ℂ) (z : ℂ) (hψ : ConductorZero (p : ℤ_[p]) ψ),
      let G := rankOneGauss hψ ω (-1)
      let β := G / (p:ℂ)
      TameQuadratic (p : ℤ_[p]) ω ∧ (∀ x, x ≠ 0 → ω x^2 = 1) ∧ ω (p : ℚ_[p]) = 1 ∧
      z^2 = (p:ℂ) ∧ β^2 = ω (-1) / (p:ℂ) ∧
      ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → ℕ) (α : Fin n → ℤ_[p]), (∀ i, IsUnit (α i)) →
      let T := diagonal (diagonalData (p : ℤ_[p]) A α)
      let e := Tuple.sort A
      let H := partitionChannels hψ ω z β A α
      ∃ P : Fin (n+1) → Polynomial ℂ,
        (∀ j σ, (P j).eval ((p:ℂ)^(-(σ : ℂ))) =
          uncenteredSeries (p : ℤ_[p]) (measure p n) ψ T ω σ j) ∧
        (∀ j k, (P j).coeff k =
          ∑ c ∈ domain (A ∘ e) j.val with level c j.val = k,
            Insertion.weight (seriesParams hψ ω z 0) (A ∘ e) (signs ω α ∘ e) c j.val) ∧
        (∀ r, 0 < r → (∀ i, A i < r) → ∀ a j,
          gunjiPartial (hψ.level r) (residue (p : ℤ_[p]) r p) (reduceMatrix (p : ℤ_[p]) r T) a j =
            G^(n-j.val) * (P j).eval ((p:ℂ)⁻¹^(a+1))) ∧
        (∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s, H (-t) 0 ≠ 0 ∧
          ∀ i : Fin (n+1), H t (Fin.last n) * H (-t) i.rev = H (-t) 0 * H t i) := by
  let : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  obtain ⟨ψ,hψ⟩ := exists_conductorZero ℚ_[p] hp
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic ℚ_[p] hp ht
  obtain ⟨z,hz⟩ := exists_beta (p:ℂ)
  let G := rankOneGauss hψ ω (-1)
  have hb : (G/(p:ℂ))^2 = ω (-1) / (p:ℂ) := by
    have hn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    unfold G
    rw [div_pow,hω.gauss_sq hp hψ (isUnit_one (M := ℤ_[p])).neg,residue_card]
    field_simp
  refine ⟨ψ,ω,z,hψ,hω,hsq,hπ,hz,hb,?_⟩
  intro n hn A α hα T e H
  have hl := haarLattice_measurable n (integer_open p)
  have hv := volume p n
  have hz' : z^2 = (Nat.card (Level (p : ℤ_[p]) 1) : ℂ) := by rw [residue_card,hz]
  have hb' : (G/(p:ℂ))^2 = ω (-1) / (Nat.card (Level (p : ℤ_[p]) 1) : ℂ) := by rw [residue_card,hb]
  refine ⟨jacquetPolynomial hl hv hp ht hψ hω A α hα,?_,
    jacquetPolynomial_coeff hl hv hp ht hψ hω hz' A α hα,?_,
    gunji_partition_equation hl hv hp ht hω hsq hb' hn hψ hz' A α hα⟩
  · intro j σ
    simpa only [residue_card] using jacquetPolynomial_eval hl hv hp ht hψ hω A α hα j σ
  · intro r hr hA a j
    simpa only [residue_card] using gunjiPartial_polynomial hl hv hp ht hψ hω hπ a j A α hα hr hA

end RamifiedSiegelSeries.Local.PadicModel

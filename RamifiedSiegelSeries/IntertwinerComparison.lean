module

public import RamifiedSiegelSeries.AdjacentAction
public import RamifiedSiegelSeries.OrbitIntegral
public import RamifiedSiegelSeries.EntryIdentity

/-!
# Integral entries and the four terminating hypergeometric blocks

The rank-one Hecke correspondence gives exactly the tridiagonal
operator in the chosen Weyl coordinates. The Fricke relation and
normalization now determine all rational entries.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Polynomial MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
include hl hv hp ht hω hsq

theorem intertwiningMatrix_adjacency (s : ℂ)
    (hr : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    columnCommutes (Nat.card (Level π 1) : ℝ) (ω (-1)) (intertwiningMatrix π μ ω s) := by
  let _ := Fintype.ofFinite (Level π 1)
  obtain ⟨d, hd⟩ := exists_adjacency hp n F
  intro j
  apply intertwining_neighbour hl hv hp ht hω hsq d s hr
  intro r f hf
  rw [hd (centered π ω n r) (hω.inducing_tame hp (inverseNorm_spec F hp) n r) f hf, centered_neg_one hp]

theorem intertwiningMatrix_entryTest
    (hβ : β ^ 2 = ω (-1) / (Nat.card (Level π 1) : ℂ))
    (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X])
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval (spectralVar π s) * intertwiningMatrix π μ ω s i j = (P i j).eval (spectralVar π s)) :
    entryTest (Nat.card (Level π 1) : ℝ) β D P :=
  entryTest_of_adjacency hl hv hp ht hω hsq hβ
    (intertwiningMatrix_adjacency hl hv hp ht hω hsq) D P hM

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.FunctionalEquation
public import RamifiedSiegelSeries.Truncation

/-! # A finite criterion for the vector functional equation

Fix the same coefficient matrix and additive characters on both sides.
The two families of weights may differ. The criterion reduces the entire
tail of matrix equations to scalar equations at a single finite level.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] [IsDomain O] {π : O} {n c h e r : ℕ}
    {T : Matrix (Fin n) (Fin n) O} {q : ℝ} {β u : ℂ}

def Compatible (π : O) (n c : ℕ)
    (w : ∀ k, Fin (n+1) → Sym n (Level π k) → ℂ) : Prop :=
  (∀ k i, Invariant (residue π (k+1) π) c (w (k+1) i)) ∧
  (∀ k i S, w (k+1) i (levelLift (timesPi π k) S) = w k i S)

variable [∀ k, Fintype (Level π k)] [∀ k, DecidableEq (Level π k)]
    {ψ : ∀ k, AddChar (Level π k) ℂ}
    {w w' : ∀ k, Fin (n+1) → Sym n (Level π k) → ℂ}

theorem weightedRow_stable (hπ : π ≠ 0) (hb : PolarBound π h T)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hψ : ∀ k, cutoff h c e ≤ k → Primitive (ψ (k+1)))
    (hχ : ∀ k x, ψ (k+1) (timesPi π k x) = ψ k x)
    (hw : Compatible π n c w) (hr : cutoff h c e ≤ r) :
    weightedRow (ψ r) (reduceMatrix π r T) (w r) =
    weightedRow (ψ (cutoff h c e)) (reduceMatrix π (cutoff h c e) T) (w (cutoff h c e)) := by
  unfold weightedRow
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedSum_stable hπ hb he ψ (fun k => w k i) hψ
    (fun k _ => hw.1 k i) hχ (fun k => hw.2 k i) hr]

/-- The quantifier over all levels beyond the bound is eliminated.
The scalar identities on the right still have to be proved for the chosen weights. -/
theorem finite_criterion (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hπ : π ≠ 0) (hb : PolarBound π h T) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hψ : ∀ k, cutoff h c e ≤ k → Primitive (ψ (k+1)))
    (hχ : ∀ k x, ψ (k+1) (timesPi π k x) = ψ k x)
    (hw : Compatible π n c w) (hw' : Compatible π n c w') (γ : ℂ) :
    let d := cutoff h c e
    (∀ k, d ≤ k →
      weightedRow (ψ k) (reduceMatrix π k T) (w' k) ∘ₗ (rawMatrix q u β n).mulVecLin =
        γ • weightedRow (ψ k) (reduceMatrix π k T) (w k)) ↔
    ∀ j, j ≤ n →
      β^n * fullEval q u n j *
        weightedSum (ψ d) (reduceMatrix π d T) (columnWeight q β (w' d) j) =
      γ * weightedSum (ψ d) (reduceMatrix π d T) (columnWeight q β (w d) j) := by
  intro d
  rw [← weighted_raw_functional_iff hq hβ hu hr]
  refine ⟨fun H => H d le_rfl, ?_⟩
  intro H k hk
  rw [weightedRow_stable hπ hb he hψ hχ hw' hk, weightedRow_stable hπ hb he hψ hχ hw hk]
  exact H

end RamifiedSiegelSeries.Local

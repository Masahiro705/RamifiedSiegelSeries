module

public import RamifiedSiegelSeries.Cancellation
public import RamifiedSiegelSeries.PolarBound
public import RamifiedSiegelSeries.LevelQuotient

/-! # Truncation for weighted Siegel sums

The two assumptions on the weight are congruence invariance and compatibility
with multiplication by the uniformizer. Characters need only be primitive, not
injective. The threshold involves a bound for the inverse polar matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

/-- With e = v(2) this is h + max(c, 1 + min(h,e)).
One can always take e = h without any hypothesis on two. -/
def cutoff (h c e : ℕ) := h + max c (1 + min h e)

variable {n h c e r : ℕ}

theorem deep_eq_zeroFiber {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {π : R} {C : Matrix (Fin n) (Fin n) R} {ψ : AddChar R ℂ} {W : Sym n R → ℂ}
    (hp : π^(r+1) = 0) (ha : ∀ x : R, π^r*x = 0 ↔ π ∣ x)
    (hb : PolarBound π h C) (he : (2:R) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ r) (hψ : Primitive ψ) (hw : Invariant π c W) :
    weightedSum ψ C W = zeroFiber π ψ C W := by
  unfold cutoff at hd
  let t := r-h
  have ht : 1 ≤ t := by unfold t; omega
  have ht' : h < t ∨ (2:R) ∣ π^(t-1) := by
    by_cases hlt : h < t
    · exact Or.inl hlt
    · right
      exact (he.resolve_right (by unfold t at hlt; omega)).trans
        (pow_dvd_pow π (by unfold t at *; omega))
  apply weightedSum_eq_zeroFiber ha
  intro B hB
  obtain ⟨i,j,hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra! hn
    exact hB (Matrix.ext hn)
  obtain ⟨v,hv⟩ := hb i
  exact nonzero_fiber hp (show t+h=r by unfold t; omega) ht ht' (by unfold t; omega)
    hw hψ hv hij

variable {O : Type*} [CommRing O] [IsDomain O] {π : O} {C : Matrix (Fin n) (Fin n) O}

section Step

variable [Fintype (Level π r)] [DecidableEq (Level π r)]
  [Fintype (Level π (r+1))] [DecidableEq (Level π (r+1))]

/-- The contribution at level r+1 equals the full sum one level below. -/
theorem weightedSum_level {ψ : AddChar (Level π (r+1)) ℂ} {ψ' : AddChar (Level π r) ℂ}
    {W : Sym n (Level π (r+1)) → ℂ} {W' : Sym n (Level π r) → ℂ}
    (hπ : π ≠ 0) (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ r) (hψ : Primitive ψ)
    (hw : Invariant (residue π (r+1) π) c W)
    (hχ : ∀ x, ψ (timesPi π r x) = ψ' x)
    (hW : ∀ S, W (levelLift (timesPi π r) S) = W' S) :
    weightedSum ψ (reduceMatrix π (r+1) C) W = weightedSum ψ' (reduceMatrix π r C) W' := by
  have he' : (2 : Level π (r+1)) ∣ (residue π (r+1) π)^e ∨ h ≤ e := by
    refine he.imp (fun h₂ => ?_) id
    simpa only [map_ofNat, map_pow] using map_dvd (residue π (r+1)) h₂
  exact (deep_eq_zeroFiber (residue_pow_zero π _) (residue_annihilator hπ r)
    (hb.map (residue π (r+1))) he' hd hψ hw).trans (zeroFiber_level hπ C hχ hW)

end Step

/-- The level is now arbitrary. No assumption is made on the shallow fibers. -/
theorem weightedSum_stable [∀ k, Fintype (Level π k)] [∀ k, DecidableEq (Level π k)]
    (hπ : π ≠ 0) (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (ψ : ∀ k, AddChar (Level π k) ℂ) (W : ∀ k, Sym n (Level π k) → ℂ)
    (hψ : ∀ k, cutoff h c e ≤ k → Primitive (ψ (k+1)))
    (hw : ∀ k, cutoff h c e ≤ k → Invariant (residue π (k+1) π) c (W (k+1)))
    (hχ : ∀ k x, ψ (k+1) (timesPi π k x) = ψ k x)
    (hW : ∀ k S, W (k+1) (levelLift (timesPi π k) S) = W k S)
    (hr : cutoff h c e ≤ r) :
    weightedSum (ψ r) (reduceMatrix π r C) (W r) =
      weightedSum (ψ (cutoff h c e)) (reduceMatrix π (cutoff h c e) C) (W (cutoff h c e)) := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (weightedSum_level hπ hb he hk (hψ k hk) (hw k hk) (hχ k) (hW k)).trans ih

end RamifiedSiegelSeries.Local

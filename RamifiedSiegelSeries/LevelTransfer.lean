module

public import RamifiedSiegelSeries.FiniteSum

/-!
# Descent of the zero fibre

The entrywise lift is additive. It need not preserve multiplication or
one. Compatibility of the coefficients and characters is recorded only
where it enters the phase of the finite sum.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Local

variable {R R' : Type*} [CommRing R] [CommRing R'] {n : ℕ}

/-- Lift a symmetric matrix entrywise along an additive homomorphism. -/
def levelLift (ι : R' →+ R) (S : Sym n R') : Sym n R :=
  ⟨S.val.map ι, S.property.map ι⟩

@[simp] theorem levelLift_apply (ι : R' →+ R) (S : Sym n R') (i j : Fin n) :
    (levelLift ι S).val i j = ι (S.val i j) := rfl

theorem levelLift_injective (ι : R' →+ R) (hinj : Function.Injective ι) :
    Function.Injective (levelLift (n := n) ι) := by
  intro S T h
  apply Subtype.ext
  refine Matrix.ext fun i j ↦ hinj ?_
  exact congrArg (fun M : Sym n R ↦ M.val i j) h

/-- No ambiguity of representatives arises even on the off-diagonal:
injectivity forces the unique lifted entries to agree across the diagonal. -/
theorem mem_range_levelLift {π : R} (ι : R' →+ R) (hinj : Function.Injective ι)
    (hrange : ∀ x : R, π ∣ x ↔ ∃ y : R', ι y = x) (S : Sym n R) :
    S ∈ Set.range (levelLift ι) ↔ ∀ i j, π ∣ S.val i j := by
  constructor
  · rintro ⟨T, rfl⟩ i j
    exact (hrange _).mpr ⟨T.val i j, rfl⟩
  · intro h
    have hx (i j : Fin n) := (hrange _).mp (h i j)
    choose f hf using hx
    have hs : (Matrix.of f).IsSymm := by
      refine Matrix.IsSymm.ext fun i j ↦ hinj ?_
      exact (hf j i).trans ((S.property.apply i j).trans (hf i j).symm)
    refine ⟨⟨Matrix.of f, hs⟩, Subtype.ext ?_⟩
    exact Matrix.ext hf

theorem pair_levelLift (ι : R' →+ R) {C : Matrix (Fin n) (Fin n) R}
    {C' : Matrix (Fin n) (Fin n) R'} (hC : ∀ i j x, C i j * ι x = ι (C' i j * x))
    (S : Sym n R') :
    pair C (levelLift ι S).val = ι (pair C' S.val) := by
  simp only [pair, levelLift_apply, map_sum, hC]

variable [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']

/-- Transfer the complete contribution of the zero fibre to the preceding level.
The sums are unnormalized, so there is no volume or index factor. -/
theorem zeroFiber_eq_lower {π : R} {ψ : AddChar R ℂ} {ψ' : AddChar R' ℂ}
    {C : Matrix (Fin n) (Fin n) R} {C' : Matrix (Fin n) (Fin n) R'}
    {W : Sym n R → ℂ} {W' : Sym n R' → ℂ}
    (ι : R' →+ R) (hinj : Function.Injective ι)
    (hrange : ∀ x : R, π ∣ x ↔ ∃ y : R', ι y = x)
    (hψ : ∀ x, ψ (ι x) = ψ' x)
    (hC : ∀ i j x, C i j * ι x = ι (C' i j * x))
    (hW : ∀ S, W (levelLift ι S) = W' S) :
    zeroFiber π ψ C W = weightedSum ψ' C' W' := by
  symm
  unfold weightedSum zeroFiber
  refine Fintype.sum_of_injective (levelLift ι) (levelLift_injective ι hinj) _ _ ?_ ?_
  · intro S hS
    exact ite_eq_right (mt (mem_range_levelLift ι hinj hrange S).mpr hS)
  · intro S
    rw [ite_eq_left ((mem_range_levelLift ι hinj hrange _).mp ⟨S, rfl⟩), hW,
      pair_levelLift ι hC, ← map_neg, hψ]

end RamifiedSiegelSeries.Local

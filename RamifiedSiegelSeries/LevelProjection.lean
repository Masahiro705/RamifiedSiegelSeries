module

public import RamifiedSiegelSeries.LevelQuotient
public import RamifiedSiegelSeries.ImageSize

/-! # Restriction of primitive characters to the preceding level -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] {π : O} {r n : ℕ}

/-- Projection from level `r+1` to `r`, in the direction opposite to `timesPi`. -/
def lowerLevel (π : O) (r : ℕ) : Level π (r+1) →+* Level π r :=
  Ideal.Quotient.lift _ (residue π r) (by
    intro x hx
    rw [residue_zero_iff]
    exact dvd_trans (pow_dvd_pow π (Nat.le_succ r)) (Ideal.mem_span_singleton.mp hx))

@[simp] theorem lowerLevel_residue (π : O) (r : ℕ) (x : O) :
    lowerLevel π r (residue π (r+1) x) = residue π r x := rfl

theorem lowerLevel_surjective (π : O) (r : ℕ) : Function.Surjective (lowerLevel π r) := by
  intro x
  obtain ⟨a, rfl⟩ := residue_surjective π r x
  exact ⟨residue π (r+1) a, rfl⟩

theorem timesPi_mul (π : O) (r : ℕ) (x : Level π r) (y : Level π (r+1)) :
    timesPi π r x * y = timesPi π r (x * lowerLevel π r y) := by
  obtain ⟨a, rfl⟩ := residue_surjective π (r+1) y
  rw [mul_comm, residue_mul_timesPi, mul_comm, lowerLevel_residue]

/-- Restriction of an additive character along the injection on the lower level. -/
def lowerChar (π : O) (r : ℕ) (ψ : AddChar (Level π (r+1)) ℂ) : AddChar (Level π r) ℂ :=
  ψ.compAddMonoidHom (timesPi π r)

@[simp] theorem lowerChar_apply (π : O) (r : ℕ) (ψ : AddChar (Level π (r+1)) ℂ) (x : Level π r) :
    lowerChar π r ψ x = ψ (timesPi π r x) := rfl

theorem lowerChar_primitive [IsDomain O] (hπ : π ≠ 0)
    {ψ : AddChar (Level π (r+1)) ℂ} (hψ : Primitive ψ) :
    Primitive (lowerChar π r ψ) := by
  intro x hx
  have hne : timesPi π r x ≠ 0 := by
    rw [← map_zero (timesPi π r)]
    exact (timesPi_injective hπ r).ne hx
  obtain ⟨y, hy⟩ := hψ _ hne
  refine ⟨lowerLevel π r y, ?_⟩
  rw [lowerChar_apply, mul_comm, ← timesPi_mul, mul_comm]
  exact hy

/-- The output vectors are injected and the input vectors are projected
surjectively, so their matrix image has the same cardinality. -/
theorem imageSize_timesPi [IsDomain O] (hπ : π ≠ 0) (r : ℕ) (S : Sym n (Level π r)) :
    imageSize (levelLift (timesPi π r) S).val = imageSize S.val :=
  imageSize_lift (timesPi π r) (lowerLevel π r)
    (timesPi_injective hπ r) (lowerLevel_surjective π r) (timesPi_mul π r) S

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.LevelQuotient

/-!
# Size of the principal power quotients

A choice of representatives of the first level gives a bijection of
sets. The bijection is not required to respect ring operations.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] {π : O} {r : ℕ}

theorem levelZero_subsingleton (π : O) : Subsingleton (Level π 0) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := residue_surjective π 0 x
  obtain ⟨b, rfl⟩ := residue_surjective π 0 y
  rw [residue_eq_iff, pow_zero]
  exact one_dvd _

/-- Reduction of any positive level to the residue ring. -/
def firstResidue (π : O) (r : ℕ) : Level π (r+1) →+* Level π 1 :=
  Ideal.Quotient.lift _ (residue π 1) (by
    intro x hx
    rw [residue_zero_iff]
    exact dvd_trans (pow_dvd_pow π (Nat.succ_pos r)) (Ideal.mem_span_singleton.mp hx))

@[simp] theorem firstResidue_residue (π : O) (r : ℕ) (a : O) :
    firstResidue π r (residue π (r+1) a) = residue π 1 a := rfl

theorem firstResidue_eq_zero (π : O) (r : ℕ) (x : Level π (r+1)) :
    firstResidue π r x = 0 ↔ residue π (r+1) π ∣ x := by
  obtain ⟨a, rfl⟩ := residue_surjective π (r+1) x
  rw [firstResidue_residue, residue_zero_iff, pow_one, timesPi_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨residue π r y, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := residue_surjective π r y
    apply_fun firstResidue π r at hy
    rw [timesPi_residue, firstResidue_residue, firstResidue_residue] at hy
    rw [← pow_one π, ← residue_zero_iff, ← hy, residue_zero_iff, pow_one]
    exact dvd_mul_right _ _

def putDigit (π : O) (r : ℕ) (p : Level π 1 × Level π r) : Level π (r+1) :=
  residue π (r+1) (Quotient.out p.1) + timesPi π r p.2

theorem firstResidue_putDigit (π : O) (r : ℕ) (p : Level π 1 × Level π r) :
    firstResidue π r (putDigit π r p) = p.1 := by
  have hz : firstResidue π r (timesPi π r p.2) = 0 :=
    (firstResidue_eq_zero π r _).mpr ((timesPi_range π r _).mpr ⟨p.2, rfl⟩)
  rw [putDigit, map_add, hz, add_zero, firstResidue_residue]
  exact Ideal.Quotient.mk_out p.1

variable [IsDomain O]

/-- Split off the first digit, leaving a class modulo the preceding power. -/
def splitLevel (hπ : π ≠ 0) (r : ℕ) : Level π (r+1) ≃ Level π 1 × Level π r := by
  refine (Equiv.ofBijective (putDigit π r) ⟨?_, ?_⟩).symm
  · intro x y h
    have h' := congrArg (firstResidue π r) h
    rw [firstResidue_putDigit, firstResidue_putDigit] at h'
    refine Prod.ext h' (timesPi_injective hπ r ?_)
    rw [putDigit, putDigit, h'] at h
    exact add_left_cancel h
  · intro x
    let a := firstResidue π r x
    let z := residue π (r+1) (Quotient.out a)
    have hz : firstResidue π r z = a := Ideal.Quotient.mk_out a
    have he : firstResidue π r (x-z) = 0 := by rw [map_sub, hz]; exact sub_self _
    obtain ⟨b, hb⟩ := (timesPi_range π r _).mp ((firstResidue_eq_zero π r _).mp he)
    refine ⟨(a,b), ?_⟩
    change z + timesPi π r b = x
    rw [hb, add_comm z, sub_add_cancel]

theorem level_finite (hπ : π ≠ 0) [Finite (Level π 1)] (r : ℕ) : Finite (Level π r) := by
  induction r with
  | zero => let := levelZero_subsingleton π; infer_instance
  | succ r ih => exact Finite.of_equiv _ (splitLevel hπ r).symm

theorem level_card (hπ : π ≠ 0) (r : ℕ) :
    Nat.card (Level π r) = Nat.card (Level π 1) ^ r := by
  induction r with
  | zero =>
    let := levelZero_subsingleton π
    rw [pow_zero, Nat.card_unique]
  | succ r ih =>
    rw [Nat.card_congr (splitLevel hπ r), Nat.card_prod, ih, pow_succ']

end RamifiedSiegelSeries.Local

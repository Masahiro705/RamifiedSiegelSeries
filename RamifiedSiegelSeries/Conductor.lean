module

public import RamifiedSiegelSeries.Primitive
public import Mathlib.Tactic.FieldSimp

/-! # Descent of a field character of conductor zero -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] {F : Type*} [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ}

/-- The character is trivial on O and nontrivial on the first fractional lattice. -/
def ConductorZero (π : O) (ψ : AddChar F ℂ) : Prop :=
  (∀ a : O, ψ (algebraMap O F a) = 1) ∧
  ∃ a : O, ψ ((algebraMap O F π)⁻¹ * algebraMap O F a) ≠ 1

theorem ConductorZero.map_ne (hψ : ConductorZero π ψ) : algebraMap O F π ≠ 0 := by
  obtain ⟨a, ha⟩ := hψ.2
  intro h
  simp [h] at ha

theorem ConductorZero.ne (hψ : ConductorZero π ψ) : π ≠ 0 := by
  intro h
  exact hψ.map_ne (by rw [h, map_zero])

theorem ConductorZero.agree (hψ : ConductorZero π ψ) (r : ℕ) {x y : O}
    (he : residue π r x = residue π r y) :
    ψ ((algebraMap O F π ^ r)⁻¹ * algebraMap O F x) =
    ψ ((algebraMap O F π ^ r)⁻¹ * algebraMap O F y) := by
  obtain ⟨z, hz⟩ := (residue_eq_iff _ _ _ _).mp he
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_mul (algebraMap O F), map_pow, mul_add,
    inv_mul_cancel_left₀ (pow_ne_zero _ hψ.map_ne), AddChar.map_add_eq_mul, hψ.1, one_mul]

/-- The additive characters on the quotient rings come from a single field character. -/
def ConductorZero.level (hψ : ConductorZero π ψ) (r : ℕ) : AddChar (Level π r) ℂ :=
  let lift := Function.surjInv (residue_surjective π r)
  let g := fun a : O => ψ ((algebraMap O F π ^ r)⁻¹ * algebraMap O F a)
  have h (x : O) : g (lift (residue π r x)) = g x :=
    hψ.agree r (Function.surjInv_eq _ _)
  { toFun := fun x => g (lift x)
    map_zero_eq_one' := by
      rw [← map_zero (residue π r), h]
      simp [g]
    map_add_eq_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := residue_surjective π r x
      obtain ⟨b,rfl⟩ := residue_surjective π r y
      rw [← map_add, h, h, h]
      simp only [g, map_add, mul_add, AddChar.map_add_eq_mul] }

@[simp] theorem ConductorZero.level_apply (hψ : ConductorZero π ψ) (r : ℕ) (a : O) :
    hψ.level r (residue π r a) = ψ ((algebraMap O F π ^ r)⁻¹ * algebraMap O F a) :=
  hψ.agree r (Function.surjInv_eq _ _)

theorem ConductorZero.compatible (hψ : ConductorZero π ψ) (r : ℕ) (x : Level π r) :
    hψ.level (r+1) (timesPi π r x) = hψ.level r x := by
  obtain ⟨a,rfl⟩ := residue_surjective π r x
  rw [timesPi_residue, level_apply, level_apply, map_mul (algebraMap O F), pow_succ', mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ hψ.map_ne]

theorem ConductorZero.primitive [IsDomain O] (hψ : ConductorZero π ψ)
    (hm : (Ideal.span {π}).IsMaximal) (r : ℕ) : Primitive (hψ.level (r+1)) := by
  obtain ⟨a, ha⟩ := hψ.2
  refine (primitive_level_iff hψ.ne hm).mpr ⟨residue π (r+1) a, ?_⟩
  rw [← map_pow, ← map_mul, level_apply, map_mul (algebraMap O F), map_pow, pow_succ, mul_inv_rev,
    mul_assoc, mul_comm (algebraMap O F a), inv_mul_cancel_left₀ (pow_ne_zero _ hψ.map_ne)]
  exact ha

end RamifiedSiegelSeries.Local

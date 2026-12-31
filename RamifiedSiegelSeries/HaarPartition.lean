module

public import RamifiedSiegelSeries.LevelQuotient
public import RamifiedSiegelSeries.CardSym

/-!
# Partition of a fractional lattice by reduction

The indices of a symmetric matrix are unordered pairs including the diagonal.
No choice of an ordering of matrix entries, or of representatives in the field,
enters the definition of a residue class.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Local

variable {ι O F : Type*} [CommRing O] [Field F] [Algebra O F]

/-- The lattice of integral vectors. -/
def integralVectors (O F : Type*) [CommRing O] [Field F] [Algebra O F] (ι : Type*) :
    Set (ι → F) := {x | ∀ i, ∃ a : O, algebraMap O F a = x i}

/-- Vectors with denominator dividing π^r. -/
def fractionalVectors (F : Type*) [Field F] [Algebra O F] (π : O) (r : ℕ) (ι : Type*) :
    Set (ι → F) :=
  {x | ∀ i, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * x i}

/-- Symmetric matrices with entries in the integral lattice. -/
abbrev haarLattice (O F : Type*) [CommRing O] [Field F] [Algebra O F] (n : ℕ) :=
  integralVectors O F (Sym2 (Fin n))

/-- Symmetric matrices with denominator dividing π^r. -/
abbrev haarBall (F : Type*) [Field F] [Algebra O F] (π : O) (r n : ℕ) :=
  fractionalVectors F π r (Sym2 (Fin n))

/-- A residue class inside the fractional lattice. -/
def residueCell (F : Type*) [Field F] [Algebra O F] (π : O) (r : ℕ) (s : ι → Level π r) :
    Set (ι → F) :=
  {x | ∀ i, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * x i ∧ residue π r a = s i}

variable {π : O} {r : ℕ}

theorem fractionalVectors_eq_iUnion (π : O) (r : ℕ) :
    fractionalVectors F π r ι = ⋃ s : ι → Level π r, residueCell F π r s := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro h
    choose a ha using (show ∀ i, ∃ a : O, algebraMap O F a =
      algebraMap O F π ^ r * x i from h)
    exact ⟨fun i => residue π r (a i), fun i => ⟨a i, ha i, rfl⟩⟩
  · rintro ⟨s, hs⟩ i
    obtain ⟨a, ha, _⟩ := hs i
    exact ⟨a, ha⟩

theorem residueCell_disjoint (hι : Function.Injective (algebraMap O F)) (π : O) (r : ℕ) :
    Pairwise (fun s t : ι → Level π r => Disjoint (residueCell F π r s) (residueCell F π r t)) := by
  intro s t h
  apply Set.disjoint_left.mpr
  intro x hs ht
  apply h
  funext i
  obtain ⟨a, ha, hs'⟩ := hs i
  obtain ⟨b, hb, ht'⟩ := ht i
  exact hs'.symm.trans ((congrArg _ (hι (ha.trans hb.symm))).trans ht')

/-- Every residue class is a translate of the integral lattice. -/
theorem residueCell_translate (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (s : ι → Level π r) :
    ∃ z : ι → F, residueCell F π r s = (fun x => z + x) ⁻¹' integralVectors O F ι := by
  let ρ := algebraMap O F
  have hp : ρ π ^ r ≠ 0 := pow_ne_zero r (fun h => hπ (hι (h.trans (map_zero ρ).symm)))
  choose a ha using fun i => residue_surjective π r (s i)
  refine ⟨fun i => -(ρ π ^ r)⁻¹ * ρ (a i), ?_⟩
  ext x
  change (∀ i, ∃ b, ρ b = ρ π ^ r * x i ∧ residue π r b = s i) ↔
    ∀ i, ∃ y, ρ y = -(ρ π ^ r)⁻¹ * ρ (a i) + x i
  refine forall_congr' fun i => ?_
  have hmul : ρ π ^ r * (-(ρ π ^ r)⁻¹ * ρ (a i) + x i) =
      ρ π ^ r * x i - ρ (a i) := by
    rw [mul_add, ← mul_assoc, mul_neg, mul_inv_cancel₀ hp, neg_one_mul, add_comm, sub_eq_add_neg]
  constructor
  · rintro ⟨b, hb, hres⟩
    obtain ⟨y, hy⟩ := (residue_eq_iff π r b (a i)).mp (hres.trans (ha i).symm)
    refine ⟨y, mul_left_cancel₀ hp ?_⟩
    rw [hmul, ← hb, ← map_sub, hy, map_mul, map_pow]
  · rintro ⟨y, hy⟩
    refine ⟨π ^ r * y + a i, ?_, ?_⟩
    · rw [map_add, map_mul, map_pow, hy, hmul, sub_add_cancel]
    · rw [← ha, residue_eq_iff, add_sub_cancel_right]
      exact dvd_mul_right _ _

end RamifiedSiegelSeries.Local

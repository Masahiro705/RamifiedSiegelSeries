module

public import RamifiedSiegelSeries.Primitive
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Primitive additive characters on principal power quotients

At positive levels, finite Pontryagin duality gives a character that is
nontrivial at the last nonzero power of π. At level zero the trivial
character already satisfies the primitivity condition.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] [IsDomain O] {π : O}

theorem exists_primitive (hπ : π ≠ 0) (hmax : (Ideal.span {π}).IsMaximal)
    (r : ℕ) [Finite (Level π r)] : ∃ ψ : AddChar (Level π r) ℂ, Primitive ψ := by
  cases r with
  | zero =>
    let := levelZero_subsingleton π
    exact ⟨1, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  | succ r =>
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (last_pow_ne_zero hπ hmax r)
    exact ⟨ψ, (primitive_level_iff hπ hmax).mpr ⟨1, by rw [one_mul]; exact hψ⟩⟩

theorem exists_primitive_of_finite_residue (hπ : π ≠ 0) (hmax : (Ideal.span {π}).IsMaximal)
    [Finite (Level π 1)] (r : ℕ) : ∃ ψ : AddChar (Level π r) ℂ, Primitive ψ := by
  let := level_finite hπ r
  exact exists_primitive hπ hmax r

end RamifiedSiegelSeries.Local

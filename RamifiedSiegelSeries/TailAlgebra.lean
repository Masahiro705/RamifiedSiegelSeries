module

public import RamifiedSiegelSeries.TailGaussian
public import RamifiedSiegelSeries.BlockMass

/-!
# Normalization of the first nonempty nonnegative block

The sum over positions of the block uses the triangular exponent of the
complement and its crossings with the block. The involution recurrence
makes the sum including the empty choice equal to one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset
open scoped Classical

theorem tail_block_mass (r : ℂ) (n : ℕ) :
    (∑ S : Finset (Fin n) with S.Nonempty,
      (∏ i : Fin n, ∏ j : Fin n, if j < i ∧ j ∈ S ∧ i ∉ S then r else 1) *
      r ^ Q (n - S.card) * blockMass r S.card) = 1 - r ^ Q n :=
  TailGaussian.total_nonempty r (blockMass r) (blockMass_zero r) (blockMass_one r)
    (blockMass_step r) n

end RamifiedSiegelSeries.Insertion

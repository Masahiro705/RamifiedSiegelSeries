module

public import RamifiedSiegelSeries.GlobalSharpSum

/-!
# Finite-index sublattices in the sum over all symmetric pairs

Fix the absolute Smith coefficients d.  A lattice of this type is the kernel
of a map to the product of the cyclic groups of orders dᵢ.  Recording the n
generator images therefore costs at most the n-th power of the index.  This
bound suffices in the full open half-plane of the primitive series.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Finset Denominator

variable {n : ℕ}

private abbrev Lattices (n : ℕ) :=
  {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index ≠ 0}

private def factors (L : Lattices n) : Fin n → ℕ := coeff L.val L.property

private theorem factors_prod (L : Lattices n) :
    ∏ i, factors L i = L.val.toAddSubgroup.index := by
  change _ = Nat.card (V n ⧸ L.val)
  rw [Nat.card_congr (L.val.quotientEquivPiZMod
    (Pi.basisFun ℤ (Fin n)) (full _ L.property)).toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod, factors, coeff]

private theorem kernel_code (L : Lattices n) {d : Fin n → ℕ} (h : factors L = d) :
    ∃ f : V n →ₗ[ℤ] ((i : Fin n) → ZMod (d i)), f.ker = L.val := by
  subst d
  let e : (V n ⧸ L.val) ≃ₗ[ℤ] ((i : Fin n) → ZMod (factors L i)) :=
    (L.val.quotientEquivPiZMod (Pi.basisFun ℤ (Fin n)) (full _ L.property)).toIntLinearEquiv
  exact ⟨e.toLinearMap.comp L.val.mkQ,
    (LinearMap.ker_comp_of_ker_eq_bot _ e.ker).trans L.val.ker_mkQ⟩

private theorem sublattice_fiber (S : Finset (Lattices n)) (d : Fin n → ℕ)
    (hd : d ∈ S.image factors) :
    #{L ∈ S | factors L = d} ≤ (∏ i, d i)^n := by
  have hd0 : ∀ i, NeZero (d i) := by
    obtain ⟨L,_,rfl⟩ := mem_image.mp hd
    intro i
    exact ⟨Int.natAbs_ne_zero.mpr (Submodule.smithNormalFormCoeffs_ne_zero _ _ i)⟩
  let T := S.filter fun L => factors L = d
  choose f hf using fun L : ↥T => kernel_code L.val (mem_filter.mp L.property).2
  let code := fun (L : ↥T) (i : Fin n) => f L (Pi.basisFun ℤ (Fin n) i)
  have hi : Function.Injective code := by
    intro L M he
    have h : f L = f M := (Pi.basisFun ℤ (Fin n)).ext fun i => congrFun he i
    exact Subtype.ext (Subtype.ext ((hf L).symm.trans ((congrArg LinearMap.ker h).trans (hf M))))
  have hc := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_pi] at hc
  simpa only [Fintype.card_fin, ZMod.card] using hc

/-- Summability of the multiplicity from dropping primitivity. -/
theorem sublattice_summable {σ : ℝ} (hσ : (n : ℝ) + 1 < σ) :
    Summable (fun L : {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index ≠ 0} =>
      (L.val.toAddSubgroup.index : ℝ)^(-σ)) := by
  have hp (L : Lattices n) : (∏ i, factors L i) ≠ 0 := by
    rw [factors_prod]
    exact L.property
  refine (summable_by_smith_type factors 1 hp
    (fun S d hd => by simpa only [one_mul] using sublattice_fiber S d hd) hσ).congr fun L => ?_
  rw [factors_prod]

end RamifiedSiegelSeries.Spherical

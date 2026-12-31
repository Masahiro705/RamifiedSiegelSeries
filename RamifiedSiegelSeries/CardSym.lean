module

public import RamifiedSiegelSeries.FiniteSum
public import Mathlib.Data.Finset.Sym

/-! # Counting symmetric matrices via unordered pairs, including repeats -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

/-- Entry functions on unordered pairs include the diagonal also in characteristic two. -/
def symEntryEquiv (n : ℕ) (R : Type*) : Sym n R ≃ (Sym2 (Fin n) → R) :=
  Equiv.trans
    { toFun := fun S ↦ ⟨S.val, fun i j ↦ (S.property.apply i j).symm⟩
      invFun := fun f ↦ ⟨Matrix.of f.val, Matrix.IsSymm.ext (fun i j ↦ f.property j i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    Sym2.lift

theorem card_sym {R : Type*} [Fintype R] [DecidableEq R] (n : ℕ) :
    Fintype.card (Sym n R) = Fintype.card R ^ (n*(n+1)/2) := by
  have h : Fintype.card (Sym2 (Fin n)) = Nat.choose (Fintype.card (Fin n) + 1) 2 :=
    Finset.card_sym2 _
  rw [Fintype.card_congr (symEntryEquiv n R), Fintype.card_fun, h, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

end RamifiedSiegelSeries.Local

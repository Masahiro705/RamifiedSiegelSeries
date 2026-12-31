module

public import RamifiedSiegelSeries.HeckeCell
public import RamifiedSiegelSeries.HeckeTransfer

/-! # Exact, finite-level equality of Hecke iterates and ball sums -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {χ : F → ℂ} {f : Block n F → ℂ}

def longState (π : O) (n : ℕ) : State π n :=
  stateOf π ⟨weyl O (Fin.last n),weyl_symplectic O _⟩

omit [IsDiscreteValuationRing O] in
theorem PrincipalSection.initial (hf : PrincipalSection π χ f) (hp : Irreducible π)
    [Fintype (Level π 0)] :
    stateValues π f (longState π n) = ∑ A : Sym n (Level π 0), cellValue π f 0 A := by
  let _ := levelZero_subsingleton π
  let Z : Sym n O := ⟨0, isSymm_zero⟩
  rw [Finset.sum_eq_single_of_mem (reduceSym π 0 Z) (Finset.mem_univ _)
      (fun _ _ h => (h (Subtype.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _))).elim),
    hf.1.cell_reduce hp,longState,hf.state]
  simp [scaledCell,bigCell,fractionSym,Z,long_weyl,fromBlocks_map]
  rw [← RingHom.mapMatrix_apply, map_neg, map_one]

section
variable [∀ r, Fintype (Level π r)]

theorem PrincipalSection.iterate_cells (hf : PrincipalSection π χ f) (hp : Irreducible π)
    (hχ : TameQuadratic π χ) (k : ℕ) :
    stateValues π ((transfer π χ)^[k] f) (longState π n) =
      ∑ A : Sym n (Level π (k*2)), cellValue π f (k*2) A := by
  induction k generalizing f with
  | zero => exact hf.initial hp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (hf.step hp), Nat.succ_mul,
      ← Equiv.sum_comp (digitEquiv hp n (k*2)), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun A _ => hf.transfer_cell hp hχ A

end

variable [Finite (Level π 1)] {ω : F → ℂ}

def translated (π : O) [Finite (Level π 1)] (ω : F → ℂ) (s : ℂ)
    (i j : Fin (n+1)) (g : Block n F) :=
  sectionAt π ω s j (g * (weyl O i).map (algebraMap O F))

theorem translated_principal (hp : Irreducible π) (hω : TameQuadratic π ω)
    (s : ℂ) (i j : Fin (n+1)) :
    PrincipalSection π (centered π ω n s) (translated π ω s i j) :=
  PrincipalSection.translate (sectionAt_standard hp hω s j).1 (weyl_symplectic O i)

theorem translated_state (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (s : ℂ) (i j : Fin (n+1)) :
    stateValues π (translated π ω s i j) = stateValues π (translated π ω 0 i j) := by
  funext k
  unfold stateValues translated
  rw [← Matrix.map_mul]
  exact sectionAt_integral hp ht hω s j (mul_mem (liftState k).property (weyl_symplectic O i))

end RamifiedSiegelSeries.Local

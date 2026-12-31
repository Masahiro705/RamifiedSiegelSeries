module

public import RamifiedSiegelSeries.AdjacentBasis
public import RamifiedSiegelSeries.AdjacentDiag

/-! # Action of one neighbour on a partial Weyl representative

The column determines the direction of the step. A pivot outside the
tail raises the Weyl index. Inside the tail, the zero parameter lowers
the index and a unit parameter gives the diagonal term. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsLocalRing O]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}
    (hf : RamifiedSection π 1 χ f) (hp : Irreducible π) (hχ : TameQuadratic π χ)
    {v w : Fin n → O} (hw : v ⬝ᵥ w = 1) {l : Fin n} (hs : ∀ j, j ≠ l → w j = 0)
    (i : Fin (n+1))

include hf hp hχ hw hs

theorem RamifiedSection.neighbour_head (hl : l.val + i.val < n) (b : O) :
    f ((weyl O i).map (algebraMap O F) * (neighbour v w b).map (algebraMap O F)) =
      f ((weyl O (⟨i.val+1, by omega⟩ : Fin (n+1))).map (algebraMap O F)) := by
  let m : Fin n := ⟨n-i.val-1, by omega⟩
  have hm : m.val + i.val + 1 = n := by dsimp [m]; omega
  rw [← Matrix.map_mul, Adjacent.boundary hf hp hχ hw hs i (by intro h; omega)
    m (by omega), Adjacent.head hf i m hm]

variable (hl : n ≤ l.val + i.val) (hv : ∀ j : Fin n, j.val + i.val < n → v j = 0)
include hl hv

theorem RamifiedSection.neighbour_tail_zero :
    f ((weyl O i).map (algebraMap O F) * (neighbour v w 0).map (algebraMap O F)) =
      χ (-1) * f ((weyl O (⟨i.val-1, by omega⟩ : Fin (n+1))).map (algebraMap O F)) := by
  let m : Fin n := ⟨n-i.val, by omega⟩
  have hm : m.val + i.val = n := by dsimp [m]; omega
  rw [← Matrix.map_mul, Adjacent.boundary hf hp hχ hw hs i (fun _ => hv)
    m (by omega), Adjacent.tail_zero hf i m hm]

theorem RamifiedSection.neighbour_tail_unit {b : O} (hb : IsUnit b) :
    f ((weyl O i).map (algebraMap O F) * (neighbour v w b).map (algebraMap O F)) =
      χ (algebraMap O F b) * f ((weyl O i).map (algebraMap O F)) := by
  let m : Fin n := ⟨n-i.val, by omega⟩
  have hm : m.val + i.val = n := by dsimp [m]; omega
  rw [← Matrix.map_mul, Adjacent.boundary hf hp hχ hw hs i (fun _ => hv)
    m (by omega), Adjacent.tail_unit hf i m hm hb]

end RamifiedSiegelSeries.Local

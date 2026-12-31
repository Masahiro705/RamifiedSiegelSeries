module

public import RamifiedSiegelSeries.WeylIntegral

/-! # Representatives of the degree-one finite Hecke correspondence -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O : Type*} [CommRing O] {π : O} {F : Type*} [Field F] [Algebra O F]

def neighbour (v w : Fin n → O) (b : O) : Block n O :=
  fromBlocks (1 + (b-1) • vecMulVec w v) (-vecMulVec w w)
    (vecMulVec v v) (1 - vecMulVec v w)

abbrev Direction (π : O) (n : ℕ) := {v : Fin n → Level π 1 // v ≠ 0}

structure NeighbourData (π : O) (n : ℕ) where
  v : Direction π n → Fin n → O
  w : Direction π n → Fin n → O
  b : Level π 1 → O
  hv : ∀ x i, residue π 1 (v x i) = x.val i
  hb : ∀ t, residue π 1 (b t) = t
  hw : ∀ x, v x ⬝ᵥ w x = 1

def NeighbourData.rep (d : NeighbourData π n) (x : Direction π n) (t : Level π 1) : Block n O :=
  neighbour (d.v x) (d.w x) (d.b t)

open scoped Classical in
def NeighbourData.act [Fintype (Level π 1)] (d : NeighbourData π n)
    (f : Block n F → ℂ) (g : Block n F) : ℂ :=
  ∑ x : Direction π n, ∑ t : Level π 1, f (g * (d.rep x t).map (algebraMap O F))

theorem neighbour_mem (v w : Fin n → O) (b : O) (h : v ⬝ᵥ w = 1) :
    neighbour v w b ∈ symplecticGroup (Fin n) O := by
  have h' : w ⬝ᵥ v = 1 := (dotProduct_comm _ _).trans h
  rw [neighbour, SymplecticGroup.fromBlocks_mem_iff]
  simp [transpose_add, transpose_sub, transpose_neg, transpose_vecMulVec, transpose_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.vecMulVec_mul_vecMulVec, h, h']

theorem NeighbourData.rep_mem (d : NeighbourData π n) (x : Direction π n) (t : Level π 1) :
    d.rep x t ∈ symplecticGroup (Fin n) O :=
  neighbour_mem _ _ _ (d.hw x)

end RamifiedSiegelSeries.Local

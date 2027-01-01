module

public import RamifiedSiegelSeries.GlobalMetric
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The rational graph chart of an integral symplectic frame -/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Chart
open Matrix Finset
variable {n : ℕ}

def delta (g : Sp n ℤ) : ℤ := g.val.toBlocks₂₂.det
abbrev Q (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev rat := Int.castRingHom ℚ
def D (g : Sp n ℤ) : Q n := rat.mapMatrix g.val.toBlocks₂₂
def C (g : Sp n ℤ) : Q n := rat.mapMatrix g.val.toBlocks₂₁
def graph (g : Sp n ℤ) : Q n := (D g)⁻¹ * C g

theorem detD (g : Sp n ℤ) : (D g).det = (delta g : ℚ) :=
  (rat.map_det _).symm

theorem d_unit {g : Sp n ℤ} (h : delta g ≠ 0) : IsUnit (D g).det := by
  rw [detD,isUnit_iff_ne_zero]
  exact_mod_cast h

theorem factor {g : Sp n ℤ} (h : delta g ≠ 0) : D g * graph g = C g := by
  rw [graph,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (d_unit h),Matrix.one_mul]

theorem graph_symm {g : Sp n ℤ} (h : delta g ≠ 0) : (graph g).IsSymm := by
  have ht := SymplecticGroup.transpose_mem g.property
  rw [← fromBlocks_toBlocks g.val,fromBlocks_transpose,SymplecticGroup.fromBlocks_mem_iff] at ht
  have hcd := ht.2.1
  simp only [transpose_transpose] at hcd
  have hq : C g * (D g)ᵀ = D g * (C g)ᵀ := by
    simpa only [map_mul] using! congrArg rat.mapMatrix hcd
  have he := congrArg (fun X => (D g)⁻¹ * X * ((D g)⁻¹)ᵀ) hq
  simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (d_unit h),Matrix.one_mul] at he
  rw [Matrix.mul_assoc,← transpose_mul,Matrix.nonsing_inv_mul _ (d_unit h),
    transpose_one,Matrix.mul_one,← transpose_mul] at he
  exact he.symm

def up (x : Fin n → ℤ) : Sp n ℤ :=
  ⟨fromBlocks 1 (replicateCol Unit x * replicateRow Unit x) 0 1, by
    simp [SymplecticGroup.fromBlocks_mem_iff,transpose_mul]⟩

theorem shear {g : Sp n ℤ} (h : delta g ≠ 0) (x : Fin n → ℤ) :
    (delta (g * up x) : ℚ) =
      (delta g : ℚ) * (1 + (fun i => (x i : ℚ)) ⬝ᵥ graph g *ᵥ (fun i => (x i : ℚ))) := by
  let y : Fin n → ℚ := fun i => x i
  have e : D (g * up x) = C g * (replicateCol Unit y * replicateRow Unit y) + D g := by
    change rat.mapMatrix ((g.val * fromBlocks 1
      (replicateCol Unit x * replicateRow Unit x) 0 1).toBlocks₂₂) = _
    rw [← fromBlocks_toBlocks g.val,fromBlocks_multiply,toBlocks_fromBlocks₂₂,Matrix.mul_one,
      map_add,map_mul,show rat.mapMatrix (replicateCol Unit x * replicateRow Unit x) =
        replicateCol Unit y * replicateRow Unit y by ext; simp [Matrix.mul_apply,y,rat]]
    rfl
  have hmul : graph g * replicateCol Unit y = replicateCol Unit (graph g *ᵥ y) := by
    ext; rfl
  rw [← detD,← detD,e,add_comm,← factor h,Matrix.mul_assoc]
  rw [show D g + D g * (graph g * (replicateCol Unit y * replicateRow Unit y)) =
      D g * (1 + graph g * (replicateCol Unit y * replicateRow Unit y)) by
        rw [Matrix.mul_add,Matrix.mul_one],det_mul,← Matrix.mul_assoc,hmul,
    det_one_add_replicateCol_mul_replicateRow]

end RamifiedSiegelSeries.Spherical.Chart

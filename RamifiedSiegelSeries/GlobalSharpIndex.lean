module

public import RamifiedSiegelSeries.GlobalSharpGraph
public import RamifiedSiegelSeries.GlobalSharpCount
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The denominator index on the rational graph chart

Writing R = D⁻¹C, the symplectic identity DAᵀ − CBᵀ = 1 gives
D⁻¹ = Aᵀ − RBᵀ. Thus any integral row x with integral xR has an
integral preimage under right multiplication by D.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Chart
open Matrix
variable {n : ℕ} {g : Sp n ℤ}

private def rowRat (x : Fin n → ℤ) : Fin n → ℚ := fun i => x i

private theorem rowRat_mul (x : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) ℤ) :
    rowRat (x ᵥ* M) = rowRat x ᵥ* rat.mapMatrix M :=
  funext (rat.map_vecMul M x)

private theorem rowRat_sub (x y : Fin n → ℤ) : rowRat (x-y) = rowRat x - rowRat y := by
  funext i
  exact Int.cast_sub _ _

private theorem graph_inverse (h : delta g ≠ 0) :
    (rat.mapMatrix g.val.toBlocks₁₁ᵀ - graph g * rat.mapMatrix g.val.toBlocks₁₂ᵀ) * D g = 1 := by
  have ht := SymplecticGroup.transpose_mem g.property
  rw [← fromBlocks_toBlocks g.val,fromBlocks_transpose,SymplecticGroup.fromBlocks_mem_iff] at ht
  have hh := congrArg Matrix.transpose ht.2.2
  simp only [transpose_mul,transpose_sub,transpose_transpose,transpose_one] at hh
  rw [mul_eq_one_comm,Matrix.mul_sub,← Matrix.mul_assoc,factor h,D,C,← map_mul,← map_mul,
    ← map_sub,hh,map_one]

/-- The row lattice of D is exactly the denominator lattice of D⁻¹C. -/
theorem graph_lattice (h : delta g ≠ 0) :
    denLattice (graph g) = LinearMap.range g.val.toBlocks₂₂ᵀ.mulVecLin := by
  ext x
  rw [mem_denLattice,LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_transpose]
  constructor
  · intro hx
    choose y hy using hx
    have he : rowRat x ᵥ* graph g = rowRat y := funext hy
    refine ⟨x ᵥ* g.val.toBlocks₁₁ᵀ - y ᵥ* g.val.toBlocks₁₂ᵀ,?_⟩
    have hi : Function.Injective (rowRat (n := n)) :=
      fun _ _ h' => funext fun i => Int.cast_injective (α := ℚ) (congrFun h' i)
    apply hi
    rw [rowRat_mul,rowRat_sub,rowRat_mul,rowRat_mul,← he,vecMul_vecMul,← vecMul_sub,
      vecMul_vecMul,← D,graph_inverse h,vecMul_one]
  · rintro ⟨y,rfl⟩ j
    refine ⟨(y ᵥ* g.val.toBlocks₂₁) j,?_⟩
    change (rowRat (y ᵥ* g.val.toBlocks₂₂) ᵥ* graph g) j = rowRat (y ᵥ* g.val.toBlocks₂₁) j
    rw [rowRat_mul,rowRat_mul,vecMul_vecMul,← D,factor h,C]

theorem graph_index (h : delta g ≠ 0) :
    (denLattice (graph g)).toAddSubgroup.index = (delta g).natAbs := by
  let f := g.val.toBlocks₂₂ᵀ.mulVecLin
  have hi : Function.Injective f :=
    Matrix.mulVec_injective_of_det_ne_zero (by rw [det_transpose]; exact h)
  let e := LinearEquiv.ofInjective f hi
  rw [graph_lattice h]
  change Nat.card ((Fin n → ℤ) ⧸ f.range) = _
  have he : (LinearMap.det f).natAbs = Nat.card ((Fin n → ℤ) ⧸ f.range) :=
    Submodule.natAbs_det_equiv _ e
  rw [← he,Matrix.det_mulVecLin,det_transpose]
  rfl

end RamifiedSiegelSeries.Spherical.Chart

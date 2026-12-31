module

public import RamifiedSiegelSeries.Neighbour
public import RamifiedSiegelSeries.OrbitBlock

/-! # Covariance of the finite neighbour sum

Modulo π a level element with upper right and lower right blocks B, D
acts on a direction and a scalar by (v,b) ↦ (Dv,b + (Dv)ᵀ Bv).
The resulting section law holds for arbitrary choices of the lifts.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
  {χ : F → ℂ} {f : Block n F → ℂ} {A B C D : Matrix (Fin n) (Fin n) O}

private theorem orbit_reduce (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hc : (residue π 1).mapMatrix C = 0) :
    ((residue π 1).mapMatrix A)ᵀ * (residue π 1).mapMatrix D = 1 := by
  have h := congrArg (residue π 1).mapMatrix (SymplecticGroup.fromBlocks_mem_iff.mp hk).2.2
  have ht (M : Matrix (Fin n) (Fin n) O) :
      (residue π 1).mapMatrix Mᵀ = ((residue π 1).mapMatrix M)ᵀ := rfl
  rwa [map_sub, map_mul, map_mul, ht, ht, hc, transpose_zero, Matrix.zero_mul, sub_zero,
    map_one] at h

/-- Two level elements with the same lower right determinant modulo π
act identically. The quotient has trivial character by the conductor law. -/
private theorem orbit_right (hf : RamifiedSection π 1 χ f)
    (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ^ 1 ∣ C i j) {R : Block n O} (hr : R ∈ symplecticGroup (Fin n) O)
    (hz : ((residue π 1).mapMatrix R).toBlocks₂₁ = 0)
    (he : ((residue π 1).mapMatrix R).toBlocks₂₂.det = ((residue π 1).mapMatrix D).det)
    (g : Block n F) :
    f (g * R.map (algebraMap O F)) = χ (algebraMap O F D.det) * f g := by
  let k := fromBlocks A B C D
  let φ := residue π 1
  have hc0 : φ.mapMatrix C = 0 :=
    Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr (hc i j)
  have ha := orbit_reduce hk hc0
  let L := k⁻¹ * R
  have hL : L ∈ symplecticGroup (Fin n) O := mul_mem (long_inv_mem hk) hr
  have hm : φ.mapMatrix L = fromBlocks ((φ.mapMatrix D)ᵀ) (-(φ.mapMatrix B)ᵀ) 0
      ((φ.mapMatrix A)ᵀ) * φ.mapMatrix R := by
    dsimp only [L, k]
    rw [map_mul, long_block_inv hk, RingHom.mapMatrix_apply, fromBlocks_map]
    have ht (M : Matrix (Fin n) (Fin n) O) : (-Mᵀ).map φ = -(φ.mapMatrix M)ᵀ := by
      rw [Matrix.map_neg _ (map_neg _)]
      rfl
    rw [ht, ht, hc0, transpose_zero, neg_zero]
    rfl
  have hz' : φ.mapMatrix L.toBlocks₂₁ = 0 := by
    change (φ.mapMatrix L).toBlocks₂₁ = 0
    rw [hm, ← fromBlocks_toBlocks (φ.mapMatrix R), fromBlocks_multiply, toBlocks_fromBlocks₂₁]
    simp only [φ, hz, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have he' : π ^ 1 ∣ L.toBlocks₂₂.det - 1 := by
    rw [← residue_eq_iff, RingHom.map_det, map_one]
    change (φ.mapMatrix L).toBlocks₂₂.det = 1
    rw [hm, ← fromBlocks_toBlocks (φ.mapMatrix R), fromBlocks_multiply, toBlocks_fromBlocks₂₂,
      Matrix.zero_mul, zero_add, det_mul]
    exact (congrArg (_ * ·) he).trans (by rw [← det_mul, ha, det_one])
  have hl : f (g * R.map (algebraMap O F)) =
      f (g * k.map (algebraMap O F) * L.map (algebraMap O F)) := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, show k * L = R from by
      rw [show L = k⁻¹ * R from rfl, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (SymplecticGroup.symplectic_det hk), Matrix.one_mul]]
  rw [hl, ← fromBlocks_toBlocks L]
  rw [← fromBlocks_toBlocks L] at hL
  rw [hf.2.2 _ _ _ _ hL (fun i j =>
    (residue_zero_iff _ _ _).mp (congrArg (fun M => M i j) hz')), hf.1 _ he', one_mul]
  exact hf.2.2 _ _ _ _ hk hc g

namespace NeighbourData

private theorem orbit_pair (d : NeighbourData π n) (x : Direction π n) :
    x.val ⬝ᵥ (residue π 1 ∘ d.w x) = 1 := by
  have h := congrArg (residue π 1) (d.hw x)
  rwa [RingHom.map_dotProduct, map_one,
    show residue π 1 ∘ d.v x = x.val from funext (d.hv x)] at h

private theorem orbit_rep (d : NeighbourData π n) (x : Direction π n) (t : Level π 1) :
    (residue π 1).mapMatrix (d.rep x t) = neighbour x.val (residue π 1 ∘ d.w x) t := by
  ext i j
  cases i <;> cases j <;>
    simp [rep, neighbour, Matrix.one_apply, vecMulVec_apply, d.hv, d.hb]

private theorem orbit_inv (d : NeighbourData π n) (x : Direction π n) (t : Level π 1) :
    let u := residue π 1 ∘ d.w x
    (residue π 1).mapMatrix ((d.rep x t)⁻¹) =
      fromBlocks (1 - vecMulVec u x.val) (vecMulVec u u)
        (-vecMulVec x.val x.val) (1 + (t - 1) • vecMulVec x.val u) := by
  dsimp only
  have h := d.rep_mem x t
  have e : (residue π 1).mapMatrix ((d.rep x t)⁻¹) =
      (neighbour x.val (residue π 1 ∘ d.w x) t)⁻¹ := by
    symm
    apply inv_eq_right_inv
    rw [← orbit_rep, ← map_mul, mul_nonsing_inv _ (SymplecticGroup.symplectic_det h), map_one]
  have hk := neighbour_mem _ _ t (d.orbit_pair x)
  rw [e, neighbour]
  rw [neighbour] at hk
  rw [long_block_inv hk, transpose_sub, transpose_one, transpose_vecMulVec, transpose_neg,
    transpose_vecMulVec, neg_neg, transpose_vecMulVec, transpose_add, transpose_one,
    transpose_smul, transpose_vecMulVec]

private theorem orbit_mod (d : NeighbourData π n)
    (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hc : (residue π 1).mapMatrix C = 0)
    (x y : Direction π n) (t : Level π 1)
    (hy : y.val = (residue π 1).mapMatrix D *ᵥ x.val) :
    let φ := residue π 1
    let u := t + y.val ⬝ᵥ (φ.mapMatrix B *ᵥ x.val)
    let L := φ.mapMatrix ((d.rep y u)⁻¹ * fromBlocks A B C D * d.rep x t)
    L.toBlocks₂₁ = 0 ∧ L.toBlocks₂₂.det = (φ.mapMatrix D).det := by
  have hy' := d.orbit_pair y
  rw [hy] at hy'
  have he : (residue π 1).mapMatrix (fromBlocks A B C D) =
      fromBlocks ((residue π 1).mapMatrix A) ((residue π 1).mapMatrix B) 0
        ((residue π 1).mapMatrix D) := by
    rw [← hc, RingHom.mapMatrix_apply, fromBlocks_map]
    rfl
  dsimp only
  rw [map_mul, map_mul, orbit_inv, orbit_rep, he]
  rw [hy]
  exact orbit_blocks _ _ _ x.val _ _ t _ (orbit_reduce hk hc) (d.orbit_pair x) hy' rfl _ _

end NeighbourData

private theorem orbit_left (hf : RamifiedSection π 1 χ f) (d : NeighbourData π n)
    (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ^ 1 ∣ C i j)
    (x y : Direction π n) (t : Level π 1)
    (hy : y.val = (residue π 1).mapMatrix D *ᵥ x.val) (g : Block n F) :
    let u := t + y.val ⬝ᵥ ((residue π 1).mapMatrix B *ᵥ x.val)
    f (g * (fromBlocks A B C D).map (algebraMap O F) * (d.rep x t).map (algebraMap O F)) =
      χ (algebraMap O F D.det) * f (g * (d.rep y u).map (algebraMap O F)) := by
  have hc0 : (residue π 1).mapMatrix C = 0 :=
    Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr (hc i j)
  obtain ⟨hz, he⟩ := d.orbit_mod hk hc0 x y t hy
  let u := t + y.val ⬝ᵥ ((residue π 1).mapMatrix B *ᵥ x.val)
  have hy' := d.rep_mem y u
  have h := orbit_right hf hk hc (mul_mem (mul_mem (long_inv_mem hy') hk) (d.rep_mem x t))
    hz he (g * (d.rep y u).map (algebraMap O F))
  rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (SymplecticGroup.symplectic_det hy'), Matrix.one_mul,
    Matrix.map_mul, ← Matrix.mul_assoc] at h
  exact h

/-- The finite neighbour sum preserves both transformation laws, for
any lift of the directions, dual vectors and scalars. -/
theorem RamifiedSection.neighbour (hf : RamifiedSection π 1 χ f) [Fintype (Level π 1)]
    (d : NeighbourData π n) : RamifiedSection π 1 χ (d.act f) := by
  classical
  refine ⟨hf.1, ?_, ?_⟩
  · intro P Q E hp g
    simp only [NeighbourData.act, Matrix.mul_assoc, hf.2.1 _ _ _ hp, Finset.mul_sum]
  intro A B C D hk hc g
  have hc0 : (residue π 1).mapMatrix C = 0 :=
    Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr (hc i j)
  let φ := residue π 1
  have hinj : Function.Injective (φ.mapMatrix D).mulVec := by
    intro v w h
    have he := congrArg ((φ.mapMatrix A)ᵀ).mulVec h
    rwa [mulVec_mulVec, mulVec_mulVec, orbit_reduce hk hc0, one_mulVec, one_mulVec] at he
  let p (x : Direction π n) : Direction π n :=
    ⟨φ.mapMatrix D *ᵥ x.val, fun h => x.property (hinj (h.trans (mulVec_zero _).symm))⟩
  have hi : Function.Injective p :=
    fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
  rw [NeighbourData.act, NeighbourData.act, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi))
    _ _ fun x => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight ((p x).val ⬝ᵥ (φ.mapMatrix B *ᵥ x.val)))
    _ _ fun t => ?_
  exact orbit_left hf d hk hc x (p x) t rfl g

end RamifiedSiegelSeries.Local

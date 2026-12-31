module

public import RamifiedSiegelSeries.WeylReduction
public import RamifiedSiegelSeries.DiagonalWeyl
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Kronecker evaluation on all Weyl representatives -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {t : Fin (n+1)}

theorem InStandardCell.integral_rank (hp : Irreducible π) {G : Block n O}
    (hg : G ∈ symplecticGroup (Fin n) O)
    (hc : InStandardCell π t (G.map (algebraMap O F))) :
    (G.toBlocks₂₁.map (residue π 1)).rank = t.val := by
  classical
  obtain ⟨P,Q,D,a,b,c,d,_,hk,hd,_,he⟩ := hc
  rw [Matrix.mul_assoc, ← Matrix.map_mul] at he
  obtain ⟨A,B,E,hp',hG,_⟩ :=
    integral_parabolic hg (mul_mem (weyl_symplectic O t) hk) he
  have ha : IsUnit a := by
    simpa using (long_level_units hp.not_isUnit hk hd 0).1
  have hE := long_parabolic_det hp'
  let hm : (Ideal.span {π^1}).IsMaximal := by
    rw [pow_one, ← hp.maximalIdeal_eq]
    exact IsLocalRing.maximalIdeal.isMaximal O
  let : Field (Level π 1) := Ideal.Quotient.field _
  have ha' : IsUnit (a.map (residue π 1)).det :=
    (isUnit_iff_isUnit_det _).mp (ha.map (residue π 1).mapMatrix)
  have hE' : IsUnit (E.map (residue π 1)).det :=
    (isUnit_iff_isUnit_det _).mp (hE.map (residue π 1).mapMatrix)
  rw [hG, reduced_lower_left t hd, rank_mul_eq_right_of_isUnit_det _ _ hE',
    rank_mul_eq_left_of_isUnit_det _ _ ha', reduce_weyl, weyl_bottom_rank]

theorem InStandardCell.weyl_eq (hp : Irreducible π) {j : Fin (n+1)}
    (hc : InStandardCell π t ((weyl O j).map (algebraMap O F))) : j = t := by
  let hm : (Ideal.span {π^1}).IsMaximal := by
    rw [pow_one, ← hp.maximalIdeal_eq]
    exact IsLocalRing.maximalIdeal.isMaximal O
  let : Field (Level π 1) := Ideal.Quotient.field _
  have he := hc.integral_rank hp (weyl_symplectic O j)
  rw [reduce_weyl, weyl_bottom_rank] at he
  exact Fin.ext he

theorem StandardSection.weyl_apply (hf : StandardSection π χ t f)
    (hp : Irreducible π) (j : Fin (n+1)) :
    f ((weyl O j).map (algebraMap O F)) = if j=t then 1 else 0 := by
  split
  · rename_i he
    rw [he, hf.2.1]
  · rename_i hne
    by_contra hu
    exact hne ((hf.2.2 _ hu).weyl_eq hp)

end RamifiedSiegelSeries.Local

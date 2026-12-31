module

public import RamifiedSiegelSeries.Section
public import Mathlib.RingTheory.LocalRing.Basic

/-! # Principal congruence subgroups on the open cell

A finite matrix congruent to the identity to positive order has an
integral lift in the same principal congruence subgroup. In particular
the integral lift can be used in the section laws before reduction.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
variable {n r c : ℕ} {O : Type*} [CommRing O] {π : O}
    {F : Type*} [Field F] [Algebra O F] {χ : F → ℂ} {f : Block n F → ℂ}

theorem det_principal {g : Matrix (Fin n) (Fin n) O}
    (hd : ∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j) :
    π^c ∣ g.det - 1 := by
  have hg : (residue π c).mapMatrix g = 1 := by
    rw [← map_one (residue π c).mapMatrix]
    exact Matrix.ext fun i j => (residue_eq_iff _ _ _ _).mpr (hd i j)
  rw [← residue_eq_iff, RingHom.map_det, hg, det_one, map_one]

theorem principal_isUnit [IsLocalRing O] (hnu : ¬ IsUnit π) (hc : 0 < c)
    {g : Matrix (Fin n) (Fin n) O}
    (hd : ∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j) :
    IsUnit g := by
  have hπ : π ∣ g.det - 1 := (dvd_pow_self _ hc.ne').trans (det_principal hd)
  apply (isUnit_iff_isUnit_det g).mpr
  have h := IsLocalRing.isUnit_or_isUnit_of_add_one
    (show g.det + -(g.det - 1) = 1 by rw [← sub_eq_add_neg, sub_sub_cancel])
  exact h.resolve_right (fun hu => hnu (isUnit_of_dvd_unit (dvd_neg.mpr hπ) hu))

/-- The lift need not be chosen by first lifting a finite inverse. -/
theorem lift_principal [IsLocalRing O] (hnu : ¬ IsUnit π) (hc : 0 < c)
    (g : Matrix (Fin n) (Fin n) (Level π r))
    (hd : ∀ i j, (residue π r π)^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) (Level π r)) i j) :
    ∃ G : Matrix (Fin n) (Fin n) O, IsUnit G ∧
      (∀ i j, π^c ∣ G i j - (1 : Matrix (Fin n) (Fin n) O) i j) ∧ reduceMatrix π r G = g := by
  choose a ha using hd
  let b (i j : Fin n) := Function.surjInv (residue_surjective π r) (a i j)
  let G := (1 : Matrix (Fin n) (Fin n) O) + π^c • Matrix.of b
  have hG (i j : Fin n) : π^c ∣ G i j - (1 : Matrix (Fin n) (Fin n) O) i j := by
    simp only [G, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  refine ⟨G, principal_isUnit hnu hc hG, hG, Matrix.ext fun i j => ?_⟩
  have h1 : residue π r ((1 : Matrix (Fin n) (Fin n) O) i j) =
      (1 : Matrix (Fin n) (Fin n) (Level π r)) i j :=
    congrArg (fun M => M i j) (map_one ((residue π r).mapMatrix (m := Fin n)))
  dsimp only [G]
  rw [reduceMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, map_add, map_mul, map_pow, h1, show residue π r (b i j) = a i j from
      Function.surjInv_eq (residue_surjective π r) (a i j), ← ha i j, add_sub_cancel]

theorem IsSiegelSection.congruence (h : IsSiegelSection π c χ f)
    (g : Matrix (Fin n) (Fin n) O) (hg : IsUnit g)
    (hd : ∀ i j, π^c ∣ g i j - (1 : Matrix (Fin n) (Fin n) O) i j) (X : Sym n F) :
    f (bigCell (Local.congruence (g.map (algebraMap O F)) X)) = f (bigCell X) := by
  have hF : IsUnit (g.map (algebraMap O F)) := hg.map (algebraMap O F).mapMatrix
  have ht (i j : Fin n) : π^c ∣ gᵀ i j - (1 : Matrix (Fin n) (Fin n) O) i j := by
    have e : (1 : Matrix (Fin n) (Fin n) O) i j = (1 : Matrix (Fin n) (Fin n) O) j i :=
      congrArg (fun M => M j i) (transpose_one (n := Fin n) (α := O))
    rw [e]
    exact hd j i
  have hdχ : χ (g.map (algebraMap O F)).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h.trivial _ (det_principal hd)
  rw [← bigCell_levi _ hF, ← Matrix.transpose_map,
    h.mul_levi _ _ ((isUnit_transpose g).mpr hg) ht, h.levi_mul _ hF, hdχ, one_mul]

end RamifiedSiegelSeries.Local

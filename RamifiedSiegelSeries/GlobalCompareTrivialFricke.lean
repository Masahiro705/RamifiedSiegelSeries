module

public import RamifiedSiegelSeries.GlobalCompareFricke
public import RamifiedSiegelSeries.TrivialTwist

/-!
# Fricke for the trivial level character

On each Weyl cell the trivial section is a product of two quadratic
sections. Their Fricke coefficients multiply and cancel the unit
character. This works over every odd residue field.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

namespace Local
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] {ω : F → ℂ} {n : ℕ}

omit [Finite (Level π 1)] in
theorem fricke_standard (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    {u : Fˣ} (hu : (u:F) = algebraMap O F π)
    (j : Fin (n+1)) {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) :
    fricke u (standardSection π ω j.rev) g =
      ω (-(↑u⁻¹:F))^j.val * standardSection π ω j g := by
  have hf := (standardSection_tame hp hω j.rev).1
  rw [weyl_expansion hp ht hω (hf.fricke hp hω hu) (standardSection_tame hp hω) hg,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hf.fricke_weyl hω,weylValue,(standardSection_tame hp hω j.rev).2.1,mul_one]
  · intro i _ hij
    have he : i.rev ≠ j.rev := fun h => hij (by rw [← Fin.rev_rev i,h,Fin.rev_rev])
    rw [hf.fricke_weyl hω,weylValue,(standardSection_tame hp hω j.rev).weyl_apply hp,
      ite_eq_right he,mul_zero,zero_mul]

theorem Trivial.fricke_sectionAt (hp : Irreducible π) (ht : IsUnit (2:O))
    {u : Fˣ} (hu : (u:F) = algebraMap O F π)
    (z : ℂ) (j : Fin (n+1)) {g : Block n F} (hg : g ∈ symplecticGroup (Fin n) F) :
    fricke u (sectionAt π (1 : F → ℂ) z j.rev) g =
      centered π (1 : F → ℂ) n z (-(↑u⁻¹:F))^j.val * sectionAt π 1 z j g := by
  obtain ⟨ω,hω,hsq,_⟩ := exists_tameQuadratic F hp ht
  rw [standard_factor hp hω hsq,standard_factor hp hω hsq,parameter_factor π hsq,mul_pow]
  change fricke u (standardSection π ω j.rev) g * fricke u (sectionAt π ω z j.rev) g = _
  rw [fricke_standard hp ht hω hu j hg,Local.fricke_sectionAt hp ht hω hu z j hg]
  ring

end Local

namespace Spherical
open Local Local.PadicModel

theorem trivialSeries_fricke {n : ℕ} (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2)
    (j : Fin (n+1)) (g : Sp n ℝ) (s : ℂ) :
    levelSeries p 1 j.rev (realFricke p g) s =
      (p:ℂ)^(n*s) * ((((p:ℂ)^(2*s))⁻¹)^j.val * levelSeries p 1 j g s) := by
  have hp := PadicInt.irreducible_p (p := p)
  let z := center n (2*s)
  let χ := centered (p:ℤ_[p]) (1 : ℚ_[p] → ℂ) n z
  have hm : UnitParameter ℤ_[p] χ := Trivial.unitParameter ℚ_[p] hp n z
  have hu : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let u := Units.mk0 (p:ℚ_[p]) hu
  have hc : χ (p:ℚ_[p]) = (p:ℂ)^(2*s) := by
    simpa using uniformizer_parameter p 1 rfl n (2*s)
  have he : χ (-(↑u⁻¹:ℚ_[p])) = ((p:ℂ)^(2*s))⁻¹ := by
    have h₁ : χ (-1) = 1 := by simpa using Trivial.unit (F := ℚ_[p]) hp n z isUnit_one.neg
    rw [← neg_one_mul,hm.1,h₁,one_mul]
    apply eq_inv_of_mul_eq_one_left
    rw [← hc,← hm.1,show (p:ℚ_[p]) = ↑u from rfl,Units.inv_mul]
    exact (Trivial.standard ℚ_[p] hp z j).1.char_one
  unfold levelSeries
  rw [globalize_fricke p (u := u) rfl hm (Trivial.standard ℚ_[p] hp z j.rev).1 g hc,← he]
  congr 1
  unfold globalize weighted finitePart
  rw [mul_left_comm (χ _ ^ j.val),← tsum_mul_left (a := χ _ ^ j.val)]
  congr 1
  refine tsum_congr fun v => ?_
  rw [Trivial.fricke_sectionAt hp (two_unit p h2) (u := u) (by simp [u]) z j
    (cast_symplectic _ (liftFrame v)),mul_assoc]

end Spherical
end RamifiedSiegelSeries

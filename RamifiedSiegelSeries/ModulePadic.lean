module

public import RamifiedSiegelSeries.ModuleRows
public import RamifiedSiegelSeries.PadicEquation
public import RamifiedSiegelSeries.HassePadic

/-!
# Local data over the p-adic numbers at every odd prime

Normalizing the tame character at −p gives ω(p) = ω(−1). The
uniformizer of the integral model is still p. The additive character
and multiplicative character are chosen once for all degrees.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open SiegelModule

/-- Apply the unit-part construction at −π and retain π as the parameter. -/
theorem exists_tameQuadratic_neg {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O} (F : Type*) [Field F] [Algebra O F]
    [IsFractionRing O F] [Finite (Level π 1)] (hp : Irreducible π) (ht : IsUnit (2:O)) :
    ∃ ω : F → ℂ, TameQuadratic π ω ∧ (∀ x, x ≠ 0 → ω x ^ 2 = 1) ∧
      ω (algebraMap O F π) = ω (-1) := by
  have hp' : Irreducible (-π) :=
    (Ideal.span_singleton_eq_span_singleton.mp (Ideal.span_singleton_neg π)).symm.irreducible hp
  have he : Level (-π) 1 = Level π 1 := by
    unfold Level
    rw [pow_one,pow_one,Ideal.span_singleton_neg]
  let _ : Finite (Level (-π) 1) := he.symm ▸ inferInstanceAs (Finite (Level π 1))
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic F hp' ht
  refine ⟨ω,⟨hω.1,fun u hu => hω.2.1 u (neg_dvd.mpr hu),hω.2.2⟩,hsq,?_⟩
  calc
    ω (algebraMap O F π) = ω (-1 * algebraMap O F (-π)) := by rw [map_neg,neg_one_mul,neg_neg]
    _ = ω (-1) := by rw [hω.1,hπ,mul_one]

namespace PadicModel

variable (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2)

/-- Normalized p-adic data in every rank, with the same characters in all ranks. -/
def moduleDatum : Datum (p : ℤ_[p]) ℚ_[p] where
  hp := PadicInt.irreducible_p
  ht := two_unit p h2
  ψ := (exists_conductorZero ℚ_[p] (PadicInt.irreducible_p (p := p))).choose
  hψ := (exists_conductorZero ℚ_[p] PadicInt.irreducible_p).choose_spec
  ω := (exists_tameQuadratic_neg ℚ_[p] PadicInt.irreducible_p (two_unit p h2)).choose
  hω := (exists_tameQuadratic_neg ℚ_[p] PadicInt.irreducible_p (two_unit p h2)).choose_spec.1
  hπ := (exists_tameQuadratic_neg ℚ_[p] PadicInt.irreducible_p (two_unit p h2)).choose_spec.2.1 _
    ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr PadicInt.irreducible_p.ne_zero)
  μ := measure p
  inv := fun _ => inferInstance
  hl := fun n => haarLattice_measurable n (integer_open p)
  hv := volume p

theorem moduleDatum_uniformizer :
    (moduleDatum p h2).ω (p : ℚ_[p]) = (moduleDatum p h2).ω (-1) := by
  rw [← map_natCast (algebraMap ℤ_[p] ℚ_[p]) p]
  exact
    (exists_tameQuadratic_neg ℚ_[p] PadicInt.irreducible_p (two_unit p h2)).choose_spec.2.2

theorem moduleDatum_sq {x : ℚ_[p]} (hx : x ≠ 0) : (moduleDatum p h2).ω x ^ 2 = 1 :=
  (exists_tameQuadratic_neg ℚ_[p] PadicInt.irreducible_p (two_unit p h2)).choose_spec.2.1 x hx

theorem moduleDatum_unit {u : ℤ_[p]} (hu : IsUnit u) :
    (moduleDatum p h2).ω u = Hasse.legendre u :=
  (Hasse.legendre_eq (moduleDatum p h2).hω hu).symm

theorem moduleDatum_measure (n : ℕ) : (moduleDatum p h2).μ n = measure p n := rfl

theorem moduleDatum_q : Datum.q (p : ℤ_[p]) = (p : ℂ) := by
  rw [Datum.q,residue_card]

theorem moduleDatum_G_sq :
    (moduleDatum p h2).G ^ 2 = Hasse.legendre (-1 : ℤ_[p]) * (p : ℂ) := by
  rw [Datum.G_sq,moduleDatum_q,Hasse.legendre_eq (moduleDatum p h2).hω isUnit_one.neg]
  simp

end PadicModel
end RamifiedSiegelSeries.Local

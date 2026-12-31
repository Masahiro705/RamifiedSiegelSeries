module

public import RamifiedSiegelSeries.GlobalHeckeCounts
public import RamifiedSiegelSeries.GlobalHeckeOrbit
public import RamifiedSiegelSeries.GlobalHeckeCompress

/-!
# The matrix on the compressed open cell of the integral double coset

Each summand evaluates a standard section on the indicated symmetric
corner of the digit of the left orbit. The variable X is the value of
the inducing parameter on the uniformizer. The common scalar in the
classical weight normalization is omitted.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Matrix Local Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {n j : ℕ}
    {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} (e : ZMod p ≃+* Level π 1) {χ : F → ℂ}

def compressed (h : j ≤ n) (χ : F → ℂ) (i : Fin (j+1)) : ℂ :=
  χ (algebraMap O F π)^j *
    ((∑ o : Orbits p n, sectionWeight π (standardSection π χ i) 1
      (resym e (corner h ((orbitEquiv p n).symm o)))) / (Fintype.card (Orbits p n) : ℂ))

theorem compressed_eq (h : j ≤ n) (χ : F → ℂ) (i : Fin (j+1)) :
    compressed e h χ i =
    χ (algebraMap O F π)^j * ((∑ S : Sym j (ZMod p),
      sectionWeight π (standardSection π χ i) 1 (resym e S)) / (p:ℂ)^Gunji.τ j) := by
  rw [compressed,card_orbits,Nat.cast_pow,← Equiv.sum_comp (orbitEquiv p n)
    (fun o => sectionWeight π (standardSection π χ i) 1 (resym e (corner h ((orbitEquiv p n).symm o))))]
  simp only [Equiv.symm_apply_apply]
  exact congrArg (_ * ·) (average_corner h
    (fun S => sectionWeight π (standardSection π χ i) 1 (resym e S)))

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    (hp : Irreducible π) (ht : IsUnit (2:O))
include hp ht

theorem quadratic_entry (hχ : TameQuadratic π χ) (h : j ≤ n) (i : Fin (j+1)) :
    compressed e h χ i = Gunji.entry p (χ (algebraMap O F π)) (χ (-1)) i.val j := by
  have hc := signed_count e hp ht hχ i
  rw [ZMod.card,Gunji.Signed.weight] at hc
  have hq : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  let X := χ (algebraMap O F π)
  rw [compressed_eq,← mul_div_assoc,
    show χ (algebraMap O F π)^j = X^i.val * X^(j-i.val) from
      ((pow_add X i.val (j-i.val)).symm.trans (congrArg (X^·) (Nat.add_sub_of_le (by omega)))).symm,mul_assoc]
  unfold X
  rw [hc]
  simp only [Gunji.entry,one_pow]
  split <;> field_simp
  ring

variable [∀ r, Fintype (Level π r)]

theorem trivial_entry (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (s : ℂ) (h : j ≤ n) (i : Fin (j+1)) :
    let χ := centered π (1 : F → ℂ) j s
    compressed e h χ i = Gunji.Trivial.entry p (χ (algebraMap O F π)) i.val j := by
  intro χ
  have hc := unsigned_count e hp ht F i
  rw [ZMod.card,Gunji.Trivial.weight] at hc
  have hq : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  let X := χ (algebraMap O F π)
  have hx : X ≠ 0 := by
    have hn := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
    intro hz
    unfold X χ at hz
    have hu := Trivial.unit (F := F) hp j s isUnit_one
    rw [map_one,← mul_inv_cancel₀ hn,(Trivial.unitParameter F hp j s).1,hz,zero_mul] at hu
    exact zero_ne_one hu
  have hs (T : Sym j (ZMod p)) :
      X^j * sectionWeight π (standardSection π χ i) 1 (resym e T) =
        X^i.val * nullStratum e j T i.val := by
    obtain ⟨l,k,hk,hk',hr,hw⟩ := Trivial.section_monomial F hp ht (resym e T)
    change X^j * sectionWeight π (sectionAt π (1 : F → ℂ) s i) 1 (resym e T) = _
    rw [hw,nullStratum,hr]
    by_cases hl : l = i
    · subst l
      rw [ite_eq_left rfl,ite_eq_left ⟨by omega,rfl⟩,mul_one,show k = j-i.val by omega]
      change X^j * (X⁻¹)^(j-i.val) = X^i.val
      rw [inv_pow,← pow_sub₀ _ hx (Nat.sub_le _ _),Nat.sub_sub_self (by omega)]
    simp [hl,show j-i.val ≠ j-l.val by omega]
  rw [compressed_eq,← mul_div_assoc,Finset.mul_sum]
  change (∑ T, X^j * _) / _ = _
  simp_rw [hs]
  rw [← Finset.mul_sum,hc]
  unfold X
  simp only [Gunji.Trivial.entry,ite_eq_left (show i.val ≤ j by omega),one_pow]
  field_simp

end RamifiedSiegelSeries.GlobalHecke

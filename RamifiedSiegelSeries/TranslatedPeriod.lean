module

public import RamifiedSiegelSeries.StandardOperator

/-! # Fourier coefficient of an open cell translated by Z

For a character of conductor zero the integral over the translated ball
agrees with the centered integral, up to the phase, if Z belongs to that
ball. Outside it the coefficient vanishes, even for an isotropic form. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
variable {n r d c h e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} {ψ : AddChar F ℂ}
    {C : Matrix (Fin n) (Fin n) O}

/-- Fourier phase on the ambient vector space. -/
def twist (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (Z : Sym n F) :=
  ψ (-pair (C.map (algebraMap O F)) Z.val)

theorem twist_sub (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O) (X Z : Sym n F) :
    twist ψ C X = twist ψ C Z * twist ψ C (symSub X Z) := by
  unfold twist
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [symSub_val, pair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  abel

theorem twist_reduce (hψ : ConductorZero π ψ) (C : Matrix (Fin n) (Fin n) O) (A : Sym n O) :
    twist ψ C (fractionSym F π r A) =
      hψ.level r (-pair (reduceMatrix π r C) (reduceSym π r A).val) := by
  rw [twist, pair_fractionSym, pair_reduceSym, ← mul_neg, ← map_neg (algebraMap O F),
    ← map_neg (residue π r), hψ.level_apply]

variable [IsDomain O] [IsFractionRing O F] [∀ k, Fintype (Level π k)]
    [∀ k, DecidableEq (Level π k)]

def translatedPeriod (hψ : ConductorZero π ψ) (C : Matrix (Fin n) (Fin n) O)
    (f : Block n F → ℂ) (d : ℕ) (Z : Sym n F) : ℂ :=
  ∑ X : Sym n (Level π d),
    f (bigCell (symSub (fractionSym F π d (symRep π d X)) Z)) *
      hψ.level d (-pair (reduceMatrix π d C) X.val)

theorem translatedPeriod_eq (hψ : ConductorZero π ψ) (hf : IsSiegelSection π c χ f)
    (C : Matrix (Fin n) (Fin n) O) (hr : d ≤ r) (A : Sym n O) :
    let Z := reduceSym π r ⟨-A.val,A.property.neg⟩
    translatedPeriod hψ C f d (fractionSym F π r A) =
    twist ψ C (fractionSym F π r A) *
      ∑ X : Sym n (Level π d), sectionWeight π f r (shiftLevel hr Z X) *
        hψ.level r (-pair (reduceMatrix π r C) (shiftLevel hr Z X).val) := by
  intro Z
  rw [translatedPeriod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hx := twist_reduce (r := d) hψ C (symRep π d X)
  rw [reduceSym_symRep] at hx
  rw [← hx, twist_sub ψ C _ (fractionSym F π r A), translated_fraction hψ.map_ne hr,
    twist_reduce hψ C (translateNumerator π r d A (symRep π d X)), ← hf.sectionWeight_reduce hψ.ne, translated_residue π hr,
    reduceSym_symRep, mul_left_comm]

open scoped Classical in
def ballPhase (π : O) (d : ℕ) (ψ : AddChar F ℂ) (C : Matrix (Fin n) (Fin n) O)
    (Z : Sym n F) : ℂ :=
  if InBall π d Z then twist ψ C Z else 0

theorem translatedPeriod_factor [IsLocalRing O]
    (hden : ∀ x : F, ∃ k : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ k * x)
    (hψ : ConductorZero π ψ) (hm : (Ideal.span {π}).IsMaximal)
    (hnu : ¬IsUnit π) (hc : 0 < c) (hf : IsSiegelSection π c χ f)
    (hb : PolarBound π h C) (he : (2:O) ∣ π^e ∨ h ≤ e)
    (hd : cutoff h c e ≤ d) (Z : Sym n F) :
    translatedPeriod hψ C f d Z = ballPhase π d ψ C Z * periodSum hψ C f d := by
  classical
  unfold ballPhase
  split
  · rename_i hZ
    obtain ⟨A,rfl⟩ := hZ
    rw [translatedPeriod_eq hψ hf C le_rfl A]
    exact congrArg (_ * ·) (shiftLevel_sum _ (fun S => sectionWeight π f d S *
      hψ.level d (-pair (reduceMatrix π d C) S.val)))
  · rename_i hZ
    obtain ⟨r, hr, A, rfl, i, j, hij⟩ := exact_denominator hψ.map_ne hden hZ
    have hA : ∃ i j, ¬ residue π r π ∣ (reduceSym π r ⟨-A.val,A.property.neg⟩).val i j := by
      refine ⟨i,j,?_⟩
      simpa only [reduceSym_apply, Matrix.neg_apply, map_neg, dvd_neg] using hij
    have hp : Primitive (hψ.level r) := by
      cases r with
      | zero => omega
      | succ r => exact hψ.primitive hm r
    rw [translatedPeriod_eq hψ hf C hr.le A, offCenter_sum hψ.ne hb he hd hr hp
      (hf.sectionWeight_invariant hψ.ne hnu hc _) _ hA, mul_zero, zero_mul]

end RamifiedSiegelSeries.Local

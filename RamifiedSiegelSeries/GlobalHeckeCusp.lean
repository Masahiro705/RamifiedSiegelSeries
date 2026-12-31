module

public import RamifiedSiegelSeries.GlobalHeckeDual
public import RamifiedSiegelSeries.GlobalHeckeMatrix

/-!
# Matrix of the normalized right action on the cusp basis

The sum ranges over the actual left orbits of the integral double coset.
Taking the symplectic adjoint and removing the similitude turns each
representative into the local right translation. We compute this action
at every Weyl representative, first reducing it to a smaller open-cell
average and then evaluating the average by the symmetric pivot recurrence.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix Finset

variable {n p j : ℕ} [Fact p.Prime] {O F : Type*} [CommRing O] [Field F]
    [Algebra O F] {π : O} (e : ZMod p ≃+* Level π 1) {χ : F → ℂ}

omit [Fact p.Prime] in
theorem trim_border (h : j ≤ n) (x : ZMod p) (y : Fin n → ZMod p) (T : Sym n (ZMod p)) :
    trim (Nat.le.step h) (border x y T) = trim h T := by
  rw [trim_tail]
  rfl

theorem average_trim (h : j ≤ n) (f : Sym j (ZMod p) → ℂ) :
    (∑ S : Sym n (ZMod p), f (trim h S)) / (p:ℂ)^Gunji.τ n =
      (∑ T, f T) / (p:ℂ)^Gunji.τ j := by
  induction h with
  | refl => simp [trim_self]
  | @step n h ih =>
    rw [← ih,sum_border]
    simp_rw [trim_border (p := p) h]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
    rw [Gunji.Trivial.τ_succ,pow_add,pow_succ (p:ℂ) n]
    have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp

theorem average_neg_trim (h : j ≤ n) (f : Sym j (ZMod p) → ℂ) :
    (∑ S : Sym n (ZMod p), f (negDigit (trim h S))) / (p:ℂ)^Gunji.τ n =
      (∑ T, f T) / (p:ℂ)^Gunji.τ j := by
  let E : Equiv.Perm (Sym j (ZMod p)) := {
    toFun := negDigit
    invFun := negDigit
    left_inv T := Subtype.ext (neg_neg T.val)
    right_inv T := Subtype.ext (neg_neg T.val) }
  rw [average_trim h (fun T => f (negDigit T)),← Equiv.sum_comp E f]
  rfl

theorem reduce_negLift (S : Sym n (ZMod p)) :
    reduceSym π 1 (negLift O S) = resym e (negDigit S) := by
  apply Subtype.ext
  ext i k
  change residue π 1 (-(((S.val i k).val : ℤ) : O)) = e (-(S.val i k))
  rw [map_neg,map_neg,Int.cast_natCast,map_natCast,← map_natCast e,ZMod.natCast_zmod_val]

/-- Canonical orbit sum at a partial Weyl representative. -/
def cuspSum (p : ℕ) [Fact p.Prime] (π : O) (χ : F → ℂ) (i t : Fin (n+1)) : ℂ :=
  (∑ o : Orbits p n, standardSection π χ i (normalized p (weyl F t) (canonical o))) /
    (Fintype.card (Orbits p n) : ℂ)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    (hπ : (p:O) = π) (hp : Irreducible π) (ht : IsUnit (2:O)) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)

include hπ hp ht hm hn hq in
theorem cusp_term (i t : Fin (n+1)) (S : Sym n (ZMod p)) :
    standardSection π χ i (normalized p (weyl F t) (representative S)) =
      χ (algebraMap O F π)^t.val *
        (if hi : i.val ≤ t.val then
          sectionWeight π (standardSection π χ ⟨i.val,by omega⟩) 1
            (resym e (negDigit (trim (Nat.le_of_lt_succ t.isLt) S))) else 0) := by
  have hu := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  rw [normalized_rep hπ hu,normalized_chart hp hm hn hq]
  have he := chart_value hp ht hm hn hq (Nat.le_of_lt_succ t.isLt)
    (fractionSym F π 1 (negLift O S)) i
  rw [show (⟨t.val,_⟩ : Fin (n+1)) = t from rfl] at he
  rw [he]
  congr 1
  split
  · rename_i hi
    let k : Fin (t.val+1) := ⟨i.val,by omega⟩
    rw [← reduce_negLift,(standardSection_standard hp.not_isUnit hm hn hq k).1.toSiegel.sectionWeight_reduce
      hp.ne_zero, trim_fraction,trim_negLift]
  · rfl

include hπ hp ht hm hn hq in
theorem cuspSum_eq (i t : Fin (n+1)) :
    cuspSum p π χ i t = if hi : i.val ≤ t.val then
      compressed e (Nat.le_of_lt_succ t.isLt) χ ⟨i.val,by omega⟩ else 0 := by
  rw [cuspSum,card_orbits,Nat.cast_pow,← Equiv.sum_comp (orbitEquiv p n)
    (fun o => standardSection π χ i (normalized p (weyl F t) (canonical o)))]
  simp only [canonical,Equiv.symm_apply_apply,cusp_term e hπ hp ht hm hn hq]
  split
  · rename_i hi
    let k : Fin (t.val+1) := ⟨i.val,by omega⟩
    rw [← Finset.mul_sum,mul_div_assoc,compressed_eq]
    exact congrArg (_ * ·) (average_neg_trim (Nat.le_of_lt_succ t.isLt)
      (fun T => sectionWeight π (standardSection π χ k) 1 (resym e T)))
  · simp

include e hπ hp ht in
/-- The quadratic operator, including entries outside the triangular region. -/
theorem cuspSum_quadratic (hχ : TameQuadratic π χ) (i t : Fin (n+1)) :
    cuspSum p π χ i t = Gunji.entry p (χ (algebraMap O F π)) (χ (-1)) i.val t.val := by
  rw [cuspSum_eq e hπ hp ht hχ.unitParameter hχ.2.1 hχ.2.2.1]
  split
  · exact quadratic_entry e hp ht hχ _ _
  · rename_i hi
    simp [Gunji.entry,hi]

include e hπ hp ht in
/-- The unramified inducing character with the same parameter on the
uniformizer, even after restricting the dimension. -/
theorem cuspSum_trivial [∀ r, Fintype (Level π r)] (F : Type*) [Field F] [Algebra O F]
    [IsFractionRing O F] (s : ℂ) (i t : Fin (n+1)) :
    let χ := centered π (1 : F → ℂ) n s
    cuspSum p π χ i t = Gunji.Trivial.entry p (χ (algebraMap O F π)) i.val t.val := by
  intro χ
  let z := s + ((n:ℂ) - t.val)/2
  have he : χ = centered π (1 : F → ℂ) t.val z := by
    funext x
    simp only [χ,z,centered,inducing]
    ring_nf
  rw [he,cuspSum_eq e hπ hp ht (Trivial.unitParameter F hp t.val z)
    (Trivial.tame F hp t.val z) (fun a ha => by rw [Trivial.unit hp _ _ ha,one_pow])]
  split
  · exact trivial_entry e hp ht F z _ _
  · rename_i hi
    simp [Gunji.Trivial.entry,hi]

end RamifiedSiegelSeries.GlobalHecke

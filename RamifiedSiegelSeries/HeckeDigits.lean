module

public import RamifiedSiegelSeries.SectionLift

/-! # Splitting two further digits of a symmetric matrix

The representatives are any fixed choice, including when the residue
characteristic is two. No cardinality or finiteness argument is needed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {O : Type*} [CommRing O] [IsDomain O] {π : O} {n r : ℕ}

def combineDigits (π : O) (r : ℕ) (A : Sym n (Level π r)) (B : Sym n (Level π 2)) : Sym n O :=
  ⟨(symRep π r A).val + π^r • (symRep π 2 B).val,
    (symRep π r A).property.add ((symRep π 2 B).property.smul _)⟩

omit [IsDomain O] in
theorem combineDigits_low (π : O) (r : ℕ) (A : Sym n (Level π r)) (B : Sym n (Level π 2)) :
    reduceSym π r (combineDigits π r A B) = A := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have he := congrArg (fun M => M.val i j) (reduceSym_symRep π r A)
  simp only [reduceSym_apply] at he
  simp only [reduceSym_apply, combineDigits, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    map_mul, map_pow, residue_pow_zero, zero_mul, add_zero, he]

theorem digit_bijective (hp : Irreducible π) (n r : ℕ) :
    Function.Bijective (fun p : Sym n (Level π r) × Sym n (Level π 2) =>
      reduceSym π (r+2) (combineDigits π r p.1 p.2)) := by
  constructor
  · rintro ⟨A,B⟩ ⟨A',B'⟩ h
    have hd (i j) : π^(r+2) ∣ (combineDigits π r A B).val i j -
        (combineDigits π r A' B').val i j :=
      (residue_eq_iff _ _ _ _).mp (congrArg (fun M => M.val i j) h)
    have ha : reduceSym π r (combineDigits π r A B) = reduceSym π r (combineDigits π r A' B') :=
      Subtype.ext <| Matrix.ext fun i j => (residue_eq_iff _ _ _ _).mpr
        ((pow_dvd_pow π (by omega : r ≤ r+2)).trans (hd i j))
    rw [combineDigits_low, combineDigits_low] at ha
    subst A'
    have hb : reduceSym π 2 (symRep π 2 B) = reduceSym π 2 (symRep π 2 B') := by
      refine Subtype.ext <| Matrix.ext fun i j => (residue_eq_iff _ _ _ _).mpr ?_
      have h' := hd i j
      simp only [combineDigits, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        add_sub_add_left_eq_sub, ← mul_sub, pow_add] at h'
      exact (mul_dvd_mul_iff_left (pow_ne_zero r hp.ne_zero)).mp h'
    rw [reduceSym_symRep, reduceSym_symRep] at hb
    rw [hb]
  · intro X
    let Y := symRep π (r+2) X
    let A := reduceSym π r Y
    have hd (i j) : π^r ∣ Y.val i j - (symRep π r A).val i j :=
      (residue_eq_iff _ _ _ _).mp (congrArg (fun M => M.val i j) (reduceSym_symRep π r A).symm)
    choose d hd using hd
    have hs : (Matrix.of d).IsSymm := by
      refine IsSymm.ext fun i j => mul_left_cancel₀ (pow_ne_zero r hp.ne_zero) ?_
      rw [Matrix.of_apply, Matrix.of_apply, ← hd, ← hd, Y.property.apply, (symRep π r A).property.apply]
    let B := reduceSym π 2 (⟨Matrix.of d,hs⟩ : Sym n O)
    refine ⟨(A,B),?_⟩
    change reduceSym π (r+2) (combineDigits π r A B) = X
    rw [← reduceSym_symRep π (r+2) X]
    refine Subtype.ext (Matrix.ext fun i j => (residue_eq_iff _ _ _ _).mpr ?_)
    have hb : π^2 ∣ (symRep π 2 B).val i j - d i j :=
      (residue_eq_iff _ _ _ _).mp (congrArg (fun M => M.val i j) (reduceSym_symRep π 2 B))
    change π^(r+2) ∣ ((symRep π r A).val i j + π^r * (symRep π 2 B).val i j) - Y.val i j
    rw [pow_add, sub_eq_iff_eq_add'.mp (hd i j), add_sub_add_left_eq_sub, ← mul_sub]
    exact mul_dvd_mul_left _ hb

def digitEquiv (hp : Irreducible π) (n r : ℕ) :
    Sym n (Level π r) × Sym n (Level π 2) ≃ Sym n (Level π (r+2)) :=
  Equiv.ofBijective _ (digit_bijective hp n r)

theorem digitEquiv_apply (hp : Irreducible π) (A : Sym n (Level π r)) (B : Sym n (Level π 2)) :
    digitEquiv hp n r (A,B) =
      reduceSym π (r+2) ⟨(symRep π r A).val + π^r • (symRep π 2 B).val,
        (symRep π r A).property.add ((symRep π 2 B).property.smul _)⟩ := rfl

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.ShiftFraction
public import RamifiedSiegelSeries.HaarExhaustion
public import RamifiedSiegelSeries.SectionDVR

/-!
# Symmetric elimination by integral changes of variables

All matrices have the original size. A stage has already cleared a
prefix of rows with nonintegral diagonal entries. Adding a multiple
of a later row and the corresponding column preserves this property.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Elim
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n k : ℕ}

def shear (v : Fin n → O) (j : Fin n) : Matrix (Fin n) (Fin n) O :=
  1 + vecMulVec v (Pi.single j 1)

theorem shear_unit {v : Fin n → O} {j : Fin n} (hj : v j = 0) :
    IsUnit (shear v j) := by
  apply IsNilpotent.isUnit_one_add
  exact ⟨2, by simp [sq, vecMulVec_mul_vecMulVec, single_dotProduct, hj]⟩

def cleared (O : Type*) [CommRing O] [Algebra O F] (k : ℕ) (X : Sym n F) : Prop :=
  ∀ i : Fin n, i.val < k →
    X.val i i ∉ Set.range (algebraMap O F) ∧ ∀ j, i ≠ j → X.val i j = 0

def stage (O : Type*) [CommRing O] [Algebra O F] (k : ℕ) (X Y : Sym n F) : Prop :=
  (∃ g : Matrix (Fin n) (Fin n) O, IsUnit g ∧ congruence (g.map (algebraMap O F)) X = Y) ∧
    cleared O k Y

def step (v : Fin n → O) (j : Fin n) (Y : Sym n F) : Sym n F :=
  congruence ((shear v j).map (algebraMap O F)) Y

theorem step_apply (v : Fin n → O) (j : Fin n) (Y : Sym n F) (i l : Fin n) :
    let ι := algebraMap O F
    (step v j Y).val i l =
      Y.val i l + ι (v i) * Y.val j l + (Y.val i j + ι (v i) * Y.val j j) * ι (v l) := by
  let ι := algebraMap O F
  have hg : (shear v j).map ι = 1 + vecMulVec (ι ∘ v) (Pi.single j (1:F)) := by
    ext a b
    by_cases h : b = j <;> simp [shear, Matrix.one_apply, vecMulVec_apply, h, ι]
  dsimp only [step, congruence]
  rw [hg, transpose_add, transpose_one, transpose_vecMulVec, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_vecMulVec, mulVec_single_one, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul,
    single_one_vecMul]
  rfl

variable {X Y : Sym n F}

theorem stage.shear_step (hs : stage O k X Y) {j : Fin n} (hj : k ≤ j.val)
    {v : Fin n → O} (hv : v j = 0) (hz : ∀ i : Fin n, i.val < k → v i = 0) :
    stage O k X (step v j Y) := by
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨g,hu,hg⟩ := hs.1
    refine ⟨shear v j * g, (shear_unit hv).mul hu, ?_⟩
    rw [step, ← hg]
    apply Subtype.ext
    simp only [congruence, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]
  · obtain ⟨hne,hoff⟩ := hs.2 i hi
    have hij := hoff j (by rintro rfl; omega)
    have row (l : Fin n) : (step v j Y).val i l = Y.val i l := by
      simp [step_apply, hz i hi, hij]
    exact ⟨by rw [row]; exact hne, fun l h => by rw [row]; exact hoff l h⟩

theorem stage.add_row (hs : stage O k X Y) {i j : Fin n} (hi : k ≤ i.val)
    (hj : k ≤ j.val) (hne : i ≠ j) (a : O) :
    ∃ Z, stage O k X Z ∧ Z.val i i =
      Y.val i i + 2 * algebraMap O F a * Y.val i j + (algebraMap O F a)^2 * Y.val j j := by
  let v : Fin n → O := Pi.single i a
  refine ⟨step v j Y, hs.shear_step hj (Pi.single_eq_of_ne hne.symm _)
    (fun l hl => Pi.single_eq_of_ne (show l ≠ i by rintro rfl; omega) _), ?_⟩
  simp only [step_apply, v, Pi.single_eq_same, Y.property.apply i j]
  ring

end RamifiedSiegelSeries.Local.Elim

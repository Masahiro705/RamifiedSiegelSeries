module

public import RamifiedSiegelSeries.GlobalHeckeGrow
public import RamifiedSiegelSeries.GlobalHeckeProjection

/-!
# The partial open cell is the image of the smaller big cell

The Weyl representatives in this development use the last j coordinates.
Trimming a complementary coordinate leaves the transformed j-by-j block
unchanged.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {R : Type*} [CommRing R] {F : Type*} [Field F] {j n : ℕ}

def trimIndex (h : j ≤ n) (i : Fin j) : Fin n := ⟨n-j+i.val,by omega⟩

def trim (h : j ≤ n) (S : Sym n R) : Sym j R :=
  ⟨S.val.submatrix (trimIndex h) (trimIndex h),S.property.submatrix _⟩

def tail (S : Sym (n+1) R) : Sym n R :=
  ⟨S.val.submatrix Fin.succ Fin.succ,S.property.submatrix _⟩

omit [CommRing R] in
theorem trim_self (S : Sym n R) : trim le_rfl S = S := by
  apply Subtype.ext
  ext i j
  simp [trim,trimIndex]

omit [CommRing R] in
theorem trim_tail (h : j ≤ n) (S : Sym (n+1) R) :
    trim (Nat.le.step h) S = trim h (tail S) := by
  have e (i : Fin j) : trimIndex (Nat.le.step h) i = (trimIndex h i).succ := by
    apply Fin.ext
    dsimp [trimIndex]
    omega
  apply Subtype.ext
  ext i j
  simp [trim,tail,e]

theorem chart_full (S : Sym n F) : chart (Fin.last n) S = bigCell S := by
  have e : proj F (Fin.last n) = 1 := by
    unfold proj
    rw [← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    simp
  simp [chart,bigCell,e]

theorem chart_grow (t : Fin (n+1)) (S : Sym (n+1) F) :
    chart t.castSucc S = grow (chart t (tail S)) := by
  let P := proj F t
  have he : proj F t.castSucc = Local.corner 0 P := by
    unfold P proj
    rw [corner_diag]
    refine congrArg diagonal (funext fun i => ?_)
    cases i using Fin.cases <;> simp [show t.val < n+1 from t.isLt]
    split_ifs <;> first | rfl | omega
  have h : Local.corner 0 P * S.val * Local.corner 0 P =
      Local.corner 0 (P * (tail S).val * P) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ,Local.corner,tail]
  change fromBlocks (1-proj F t.castSucc) (-(proj F t.castSucc)) (proj F t.castSucc)
    (proj F t.castSucc * S.val * proj F t.castSucc+(1-proj F t.castSucc)) =
    grow (fromBlocks (1-P) (-P) P (P * (tail S).val * P+(1-P)))
  rw [grow_blocks,he,h,← corner_identity F n,corner_neg,corner_sub,corner_add]
  simp

variable {O : Type*} [CommRing O] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} {χ : F → ℂ}
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)

include hp ht hm hn hq in
theorem chart_value (h : j ≤ n) (S : Sym n F) (i : Fin (n+1)) :
    standardSection π χ i (chart ⟨j,by omega⟩ S) =
      if hi : i.val ≤ j then
        standardSection π χ ⟨i.val,by omega⟩ (bigCell (trim h S)) else 0 := by
  induction h with
  | refl =>
    rw [dite_eq_left (show i.val ≤ j from Nat.le_of_lt_succ i.isLt),trim_self,← chart_full]
    rfl
  | @step n h ih =>
    let t : Fin (n+1) := ⟨j,Nat.lt_succ_of_le h⟩
    change standardSection π χ i (chart t.castSucc S) = _
    rw [chart_grow,grow_value hp ht hm hn hq (chart_mem _ _),trim_tail]
    split
    · exact ih (tail S) _
    · rename_i hi
      rw [dite_eq_right (fun hk => hi (hk.trans h))]

include hp hm hn hq in
theorem normalized_chart (t i : Fin (n+1)) (u : Fˣ) (S : Sym n F) :
    standardSection π χ i (similitude u⁻¹ (weyl F t) * unipotent S) =
      χ (u:F)^t.val * standardSection π χ i (chart t S) := by
  obtain ⟨A,B,D,hD,he,hg⟩ := cross_factor t S
  have hs := (standardSection_standard hp.not_isUnit hm hn hq i).1.2.1
  have h1 : χ 1 = 1 := by simpa using hn 1 (by simp)
  rw [scale_weyl,Matrix.mul_assoc,hs _ _ _ (partialUnit_mem u t),partialUnit_det,
    hm.map_pow h1,hg,hs _ _ _ hD,he,h1,one_mul]

end RamifiedSiegelSeries.GlobalHecke

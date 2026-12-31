module

public import RamifiedSiegelSeries.Pivot

/-! # Reduction of the large cell to a partial diagonal plus an integral matrix -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Elim
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n k r : ℕ}
    {X Y : Sym n F} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem next (hp : Irreducible π) (hs : stage O k X Y)
    (p : Fin n) (hpk : p.val = k)
    (hb : ∀ i : Fin n, k ≤ i.val → bounded π (r+1) (Y.val i p))
    (hpiv : ¬ bounded π r (Y.val p p)) :
    ∃ Z, stage O (k+1) X Z := by
  have hi : Y.val p p ∉ Set.range (algebraMap O F) := by
    rintro ⟨a,ha⟩
    exact hpiv ⟨π^r*a, by rw [map_mul, map_pow, ha]⟩
  have hv (i : Fin n) : ∃ a : O, (i.val ≤ k → a = 0) ∧
      (k < i.val → Y.val i p + algebraMap O F a * Y.val p p = 0) := by
    rcases le_or_gt i.val k with h|h
    · exact ⟨0,fun _ => rfl, fun h' => (not_lt_of_ge h h').elim⟩
    obtain ⟨a,ha⟩ := pivot_ratio hp (hb p hpk.ge) hpiv (hb i h.le)
    exact ⟨a,fun h' => (not_lt_of_ge h' h).elim,fun _ => ha⟩
  choose v hz he using hv
  have hvp := hz p hpk.le
  have h' := hs.shear_step hpk.ge hvp (fun i h => hz i h.le)
  refine ⟨_, h'.1, fun i h => ?_⟩
  by_cases hlt : i.val < k
  · exact h'.2 i hlt
  have hip : i = p := Fin.ext (by omega)
  subst i
  refine ⟨by simpa [step_apply,hvp] using hi, fun j hj => ?_⟩
  rw [← (step v p Y).property.apply p j]
  by_cases hjl : j.val < k
  · exact (h'.2 j hjl).2 p (Ne.symm hj)
  simpa only [step_apply, hvp, map_zero, mul_zero, add_zero] using he j
    (show k < j.val by by_contra hle; exact hj (Fin.ext (by omega)))

def tailIntegral (O : Type*) [CommRing O] [Algebra O F] (k : ℕ) (Y : Sym n F) : Prop :=
  ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → Y.val i j ∈ Set.range (algebraMap O F)

theorem advance (hp : Irreducible π) (ht : IsUnit (2:O)) (hk : k < n)
    (hs : stage O k X Y) :
    tailIntegral O k Y ∨ ∃ Z, stage O (k+1) X Z := by
  classical
  let p : Fin n := ⟨k,hk⟩
  have H := stage_bound hp p X k
  have h := Nat.find_spec H
  generalize hn : Nat.find H = r at h
  cases r with
  | zero =>
    left
    intro i j hi hj
    simpa only [bounded, pow_zero, one_mul, Set.mem_range] using
      bounded_tail ht p le_rfl h hs i j hi hj
  | succ r =>
    right
    have hx := Nat.find_min H (show r < Nat.find H by omega)
    push Not at hx
    obtain ⟨Z,hZ,hpiv⟩ := hx
    exact next hp hZ p rfl (fun i hi => bounded_tail ht p le_rfl h hZ i p hi le_rfl) hpiv

theorem finish (hp : Irreducible π) (ht : IsUnit (2:O)) (m : ℕ)
    (hk : k + m = n) (hs : stage O k X Y) :
    ∃ l ≤ n, ∃ Z, stage O l X Z ∧ tailIntegral O l Z := by
  induction m generalizing k Y with
  | zero =>
    exact ⟨k, by omega, Y, hs, fun i j hi _ => by omega⟩
  | succ m ih =>
    rcases advance hp ht (show k < n by omega) hs with h|⟨Z,hZ⟩
    · exact ⟨k, by omega, Y, hs, h⟩
    exact ih (k := k+1) (by omega) hZ

theorem diagonal_reduction (hp : Irreducible π) (ht : IsUnit (2:O)) (X : Sym n F) :
    ∃ (g : Matrix (Fin n) (Fin n) O) (l : ℕ) (v : Fin n → F) (A : Sym n O),
      IsUnit g ∧ l ≤ n ∧
      (∀ i : Fin n, i.val < l → v i ∉ Set.range (algebraMap O F)) ∧
      (∀ i : Fin n, l ≤ i.val → v i = 0) ∧
      (congruence (g.map (algebraMap O F)) X).val = diagonal v + A.val.map (algebraMap O F) := by
  classical
  have h₀ : stage O 0 X X := by
    refine ⟨⟨1,isUnit_one,?_⟩, fun i hi => by omega⟩
    have h1 : (1 : Matrix (Fin n) (Fin n) O).map (algebraMap O F) = 1 :=
      map_one (algebraMap O F).mapMatrix
    simp [h1, congruence]
  obtain ⟨l,hl,Z,⟨⟨g,hg,he⟩,hZ⟩,htail⟩ := finish hp ht n (by omega) h₀
  let v := fun i : Fin n => if i.val < l then Z.val i i else 0
  let B := Z.val - diagonal v
  have hb (i j : Fin n) : B i j ∈ Set.range (algebraMap O F) := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val < l
      · exact ⟨0,by simp [B,v,hi]⟩
      simpa [B,v,hi] using htail i i (le_of_not_gt hi) (le_of_not_gt hi)
    rw [show B i j = Z.val i j by simp [B, diagonal_apply_ne _ hij]]
    by_cases hi : i.val < l
    · exact ⟨0,by rw [map_zero, (hZ i hi).2 j hij]⟩
    by_cases hj : j.val < l
    · exact ⟨0,by rw [map_zero, ← Z.property.apply i j, (hZ j hj).2 i (Ne.symm hij)]⟩
    exact htail i j (le_of_not_gt hi) (le_of_not_gt hj)
  choose a ha using hb
  have hs : (Matrix.of a).IsSymm := by
    have hB : B.IsSymm := Z.property.sub (isSymm_diagonal v)
    exact IsSymm.ext fun i j => IsFractionRing.injective O F
      ((ha j i).trans ((hB.apply i j).trans (ha i j).symm))
  refine ⟨g,l,v,⟨Matrix.of a,hs⟩,hg,hl,fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simpa only [v, ite_eq_left hi] using (hZ i hi).1
  · simp [v, not_lt.mpr hi]
  · have hA : (Matrix.of a).map (algebraMap O F) = B := Matrix.ext ha
    rw [he]
    exact (eq_add_of_sub_eq' hA.symm)

end RamifiedSiegelSeries.Local.Elim

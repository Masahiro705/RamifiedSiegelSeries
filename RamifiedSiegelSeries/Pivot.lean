module

public import RamifiedSiegelSeries.Elimination

/-! # Finding a diagonal pivot

The worst denominator of the first remaining diagonal entry, over the
integral orbit, bounds all remaining entries. Polarization is used only
here, under the hypothesis that two is a unit.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Elim
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n k r : ℕ}
    {X Y : Sym n F}

def bounded (π : O) (r : ℕ) (x : F) : Prop :=
  ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * x

theorem bounded.add {x y : F} (hx : bounded π r x) (hy : bounded π r y) :
    bounded π r (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b, by rw [map_add, ha, hb, mul_add]⟩

theorem bounded.sub {x y : F} (hx : bounded π r x) (hy : bounded π r y) :
    bounded π r (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b, by rw [map_sub, ha, hb, mul_sub]⟩

theorem bounded.half (ht : IsUnit (2:O)) {x : F} (hx : bounded π r (2*x)) :
    bounded π r x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := ht.exists_right_inv
  refine ⟨b*a, ?_⟩
  have hh : algebraMap O F b * 2 = 1 := by
    rw [mul_comm]
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap O F) hb
  rw [map_mul, ha, mul_left_comm, ← mul_assoc (algebraMap O F b), hh, one_mul]

theorem bounded_diag (ht : IsUnit (2:O)) (p : Fin n) (hp : k ≤ p.val)
    (h : ∀ Z, stage O k X Z → bounded π r (Z.val p p))
    (hs : stage O k X Y) (i : Fin n) (hi : k ≤ i.val) : bounded π r (Y.val i i) := by
  by_cases hpi : p = i
  · subst i; exact h _ hs
  obtain ⟨U,hU,hu⟩ := hs.add_row hp hi hpi 1
  obtain ⟨V,hV,hv⟩ := hs.add_row hp hi hpi (-1)
  have hsum := ((h _ hU).add (h _ hV)).sub ((h _ hs).add (h _ hs))
  rw [hu,hv,map_one,map_neg,map_one] at hsum
  apply bounded.half ht
  convert hsum using 1
  ring

theorem bounded_tail (ht : IsUnit (2:O)) (p : Fin n) (hp : k ≤ p.val)
    (h : ∀ Z, stage O k X Z → bounded π r (Z.val p p)) (hs : stage O k X Y)
    (i j : Fin n) (hi : k ≤ i.val) (hj : k ≤ j.val) : bounded π r (Y.val i j) := by
  by_cases hij : i = j
  · subst j; exact bounded_diag ht p hp h hs i hi
  obtain ⟨U,hU,hu⟩ := hs.add_row hi hj hij 1
  have ha := ((bounded_diag ht p hp h hU i hi).sub
    (bounded_diag ht p hp h hs i hi)).sub (bounded_diag ht p hp h hs j hj)
  rw [hu, map_one] at ha
  apply bounded.half ht
  convert ha using 1
  ring

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem stage_bound (hp : Irreducible π) (p : Fin n) (X : Sym n F) (k : ℕ) :
    ∃ r, ∀ Y, stage O k X Y → bounded π r (Y.val p p) := by
  have hn := (map_ne_zero_iff (algebraMap O F) (IsFractionRing.injective O F)).mpr hp.ne_zero
  obtain ⟨r,_,A,ha⟩ := exists_inBall hn (denominator_of_dvr F hp) X 0
  refine ⟨r, fun Y hY => ?_⟩
  obtain ⟨g,_,rfl⟩ := hY.1
  rw [ha]
  let B := congruence g A
  have he : congruence (g.map (algebraMap O F)) (fractionSym F π r A) = fractionSym F π r B := by
    apply Subtype.ext
    simp only [B, congruence, fractionSym, Matrix.map_mul, transpose_map,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [he, fractionSym_apply]
  unfold bounded
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hn)]
  exact ⟨_,rfl⟩

theorem pivot_ratio (hp : Irreducible π) {x y : F} (hx : bounded π (r+1) x)
    (hx' : ¬ bounded π r x) (hy : bounded π (r+1) y) :
    ∃ a : O, y + algebraMap O F a * x = 0 := by
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hy
  have hn := (map_ne_zero_iff (algebraMap O F) (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hu : IsUnit b := by
    by_contra h
    change b ∈ IsLocalRing.maximalIdeal O at h
    rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at h
    obtain ⟨u,rfl⟩ := h
    apply hx'
    refine ⟨u,mul_left_cancel₀ hn ?_⟩
    rwa [map_mul, pow_succ', mul_assoc] at hb
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  refine ⟨-(c*u),mul_left_cancel₀ (pow_ne_zero (r+1) hn) ?_⟩
  rw [mul_add, mul_left_comm _ _ x, ← hb, ← hc, mul_zero, ← map_mul, ← map_add,
    neg_mul, mul_assoc, mul_comm u b, hu, mul_one, add_neg_cancel, map_zero]

end RamifiedSiegelSeries.Local.Elim

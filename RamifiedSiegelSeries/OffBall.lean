module

public import RamifiedSiegelSeries.Truncation

/-!
# Cancellation on translated balls

At level `r > d`, the translate by `Z` of the ball of level `d` is the
fiber with equation `π^d S = π^d Z`. Its indicator is invariant under
matrices congruent to the identity modulo `π^(r-d)`. This allows the
same rank-one changes of variables as for the ball centered at zero.
-/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries.Local

variable {O : Type*} [CommRing O] {π : O} {n h c e d r : ℕ}
  {C : Matrix (Fin n) (Fin n) O}

section Fiber
variable [IsDomain O] [Fintype (Level π r)] [DecidableEq (Level π r)]
  {ψ : AddChar (Level π r) ℂ} {W : Sym n (Level π r) → ℂ}

/-- Each translate outside the centered ball gives zero separately. -/
theorem offCenter_fiber (hπ : π ≠ 0) (hb : PolarBound π h C)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : cutoff h c e ≤ d) (hr : d < r)
    (hψ : Primitive ψ) (hw : Invariant (residue π r π) c W)
    (Z : Sym n (Level π r)) (hZ : ∃ i j, ¬ residue π r π ∣ Z.val i j) :
    fiber ((residue π r π)^d) ((residue π r π)^d • Z.val) ψ (reduceMatrix π r C) W = 0 := by
  cases r with
  | zero => omega
  | succ m =>
    let p := residue π (m+1) π
    let V : Sym n (Level π (m+1)) → ℂ :=
      fun S => if p^d • S.val = p^d • Z.val then W S else 0
    have hp : p^(m+1) = 0 := residue_pow_zero π _
    have haz : p^d * p^(m+1-d) = 0 := by rw [← pow_add, Nat.add_sub_of_le hr.le, hp]
    have hv : Invariant p (max c (m+1-d)) V := by
      intro g hg hdv S
      have hg' := hw g hg (fun i j => (pow_dvd_pow p (le_max_left c (m+1-d))).trans (hdv i j))
      unfold V
      rw [fixed_label haz g (fun i j =>
        (pow_dvd_pow p (le_max_right c (m+1-d))).trans (hdv i j)), hg']
    have he' : (2 : Level π (m+1)) ∣ p^e ∨ h ≤ e := by
      refine he.imp (fun h₂ => ?_) id
      simpa only [p, map_ofNat, map_pow] using map_dvd (residue π (m+1)) h₂
    have hc : cutoff h (max c (m+1-d)) e ≤ m := by unfold cutoff at *; omega
    calc
      _ = weightedSum ψ (reduceMatrix π (m+1) C) V := by
        simp only [fiber, weightedSum, V, p, ite_mul, zero_mul]
      _ = zeroFiber p ψ (reduceMatrix π (m+1) C) V :=
        deep_eq_zeroFiber hp (residue_annihilator hπ m) (hb.map (residue π (m+1))) he' hc hψ hv
      _ = 0 := by
        obtain ⟨i,j,hij⟩ := hZ
        refine Finset.sum_eq_zero fun S _ => ?_
        split
        · rename_i hS
          have hne : p^d • S.val ≠ p^d • Z.val := by
            intro heq
            have hentry : p^d * S.val i j = p^d * Z.val i j :=
              congrArg (fun M : Matrix (Fin n) (Fin n) (Level π (m+1)) => M i j) heq
            have heq' := congrArg (p^(m-d) * ·) hentry
            simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (show d ≤ m by omega)] at heq'
            exact hij ((residue_annihilator hπ m _).mp
              (heq'.symm.trans ((residue_annihilator hπ m _).mpr (hS i j))))
          simp only [V, ite_eq_right hne, zero_mul]
        · rfl

end Fiber

/-- Inclusion of level d in level r, by multiplying representatives by π^(r-d). -/
def scaleLevel (π : O) (hr : d ≤ r) : Level π d →+ Level π r :=
  QuotientAddGroup.lift (Ideal.span {π ^ d}).toAddSubgroup
    ((residue π r).toAddMonoidHom.comp (AddMonoidHom.mulLeft (π^(r-d)))) (by
      intro x hx
      change x ∈ Ideal.span {π ^ d} at hx
      change residue π r (π^(r-d)*x) = 0
      rw [residue_zero_iff]
      have ha : π^(r-d) * π^d = π^r := by rw [← pow_add, Nat.sub_add_cancel hr]
      rw [← ha]
      exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp hx))

@[simp] theorem scaleLevel_residue (π : O) (hr : d ≤ r) (x : O) :
    scaleLevel π hr (residue π d x) = residue π r (π^(r-d)*x) := rfl

theorem scaleLevel_injective [IsDomain O] (hπ : π ≠ 0) (hr : d ≤ r) :
    Function.Injective (scaleLevel π hr) := by
  intro x y
  obtain ⟨a, rfl⟩ := residue_surjective π d x
  obtain ⟨b, rfl⟩ := residue_surjective π d y
  have ha : π^(r-d) * π^d = π^r := by rw [← pow_add, Nat.sub_add_cancel hr]
  rw [scaleLevel_residue, scaleLevel_residue, residue_eq_iff, residue_eq_iff, ← mul_sub, ← ha]
  rintro ⟨z, hz⟩
  exact ⟨z, mul_left_cancel₀ (pow_ne_zero _ hπ) (by rw [hz, mul_assoc])⟩

theorem scaleLevel_range (π : O) (hr : d ≤ r) (x : Level π r) :
    (residue π r π)^(r-d) ∣ x ↔ ∃ y, scaleLevel π hr y = x := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective π r z
    exact ⟨residue π d a, by rw [scaleLevel_residue, map_mul, map_pow]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective π d y
    rw [scaleLevel_residue, map_mul, map_pow]
    exact dvd_mul_right _ _

theorem scaleLevel_annihilator [IsDomain O] (hπ : π ≠ 0) (hr : d ≤ r) (x : Level π r) :
    (residue π r π)^d * x = 0 ↔ (residue π r π)^(r-d) ∣ x := by
  constructor
  · obtain ⟨a, rfl⟩ := residue_surjective π r x
    intro h
    have ha : π^d * π^(r-d) = π^r := by rw [← pow_add, Nat.add_sub_of_le hr]
    rw [← map_pow, ← map_mul, residue_zero_iff, ← ha] at h
    obtain ⟨b,hb⟩ := h
    have hab : a = π^(r-d) * b := mul_left_cancel₀ (pow_ne_zero _ hπ) (by rw [hb, mul_assoc])
    rw [hab, map_mul, map_pow]
    exact dvd_mul_right _ _
  · rintro ⟨z, rfl⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, residue_pow_zero, zero_mul]

/-- A translated inclusion of a ball, in the coordinates of the larger ball. -/
def shiftLevel (hr : d ≤ r) (Z : Sym n (Level π r)) (X : Sym n (Level π d)) :
    Sym n (Level π r) :=
  ⟨Z.val + (levelLift (scaleLevel π hr) X).val,
    Z.property.add (levelLift (scaleLevel π hr) X).property⟩

@[simp] theorem shiftLevel_apply (hr : d ≤ r) (Z : Sym n (Level π r)) (X : Sym n (Level π d))
    (i j : Fin n) : (shiftLevel hr Z X).val i j = Z.val i j + scaleLevel π hr (X.val i j) := rfl

theorem shiftLevel_injective [IsDomain O] (hπ : π ≠ 0) (hr : d ≤ r) (Z : Sym n (Level π r)) :
    Function.Injective (shiftLevel hr Z) := by
  intro X Y he
  apply levelLift_injective _ (scaleLevel_injective hπ hr)
  apply Subtype.ext
  exact add_left_cancel (a := Z.val) (congrArg Subtype.val he)

theorem mem_range_shiftLevel [IsDomain O] (hπ : π ≠ 0) (hr : d ≤ r) (Z S : Sym n (Level π r)) :
    S ∈ Set.range (shiftLevel hr Z) ↔ (residue π r π)^d • S.val = (residue π r π)^d • Z.val := by
  let Y : Sym n (Level π r) := ⟨S.val - Z.val, S.property.sub Z.property⟩
  have hrange : S ∈ Set.range (shiftLevel hr Z) ↔ Y ∈ Set.range (levelLift (scaleLevel π hr)) := by
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨X, Subtype.ext (eq_sub_iff_add_eq.mpr ?_)⟩
      rw [add_comm]
      exact congrArg Subtype.val hX
    · rintro ⟨X, hX⟩
      refine ⟨X, Subtype.ext ?_⟩
      change Z.val + (levelLift (scaleLevel π hr) X).val = S.val
      rw [hX, add_comm]
      exact sub_add_cancel _ _
  rw [hrange, mem_range_levelLift _ (scaleLevel_injective hπ hr) (scaleLevel_range π hr),
    ← sub_eq_zero, ← smul_sub, ← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j => (scaleLevel_annihilator hπ hr (Y.val i j)).symm

theorem shiftLevel_sum [Fintype (Level π d)] [DecidableEq (Level π d)]
    (Z : Sym n (Level π d)) (f : Sym n (Level π d) → ℂ) :
    (∑ X, f (shiftLevel le_rfl Z X)) = ∑ X, f X := by
  have hid (x : Level π d) : scaleLevel π (le_refl d) x = x := by
    obtain ⟨a, rfl⟩ := residue_surjective π d x
    simp
  have hinj : Function.Injective (shiftLevel le_rfl Z) := by
    intro X Y he
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have he' := congrArg (fun S : Sym n (Level π d) => S.val i j) he
    simpa only [shiftLevel_apply, hid, add_right_inj] using he'
  exact Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj))
    _ _ (fun _ => rfl)

variable [IsDomain O] [Fintype (Level π r)] [DecidableEq (Level π r)]
  [Fintype (Level π d)] [DecidableEq (Level π d)]
  {ψ : AddChar (Level π r) ℂ} {W : Sym n (Level π r) → ℂ}

/-- Sums over the smaller ball after translating away from the origin.
The center has *exact* denominator π^r, and the radius corresponds to d. -/
theorem offCenter_sum (hπ : π ≠ 0) (hb : PolarBound π h C)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : cutoff h c e ≤ d) (hr : d < r)
    (hψ : Primitive ψ) (hw : Invariant (residue π r π) c W)
    (Z : Sym n (Level π r)) (hZ : ∃ i j, ¬ residue π r π ∣ Z.val i j) :
    (∑ X, W (shiftLevel hr.le Z X) *
      ψ (-pair (reduceMatrix π r C) (shiftLevel hr.le Z X).val)) = 0 := by
  refine Eq.trans ?_ (offCenter_fiber hπ hb he hd hr hψ hw Z hZ)
  unfold fiber
  refine Fintype.sum_of_injective (shiftLevel hr.le Z) (shiftLevel_injective hπ hr.le Z)
    _ _ ?_ ?_
  · intro S hS
    exact ite_eq_right (mt (mem_range_shiftLevel hπ hr.le Z S).mpr hS)
  · intro X
    exact (ite_eq_left ((mem_range_shiftLevel hπ hr.le Z _).mp ⟨X,rfl⟩)).symm

end RamifiedSiegelSeries.Local

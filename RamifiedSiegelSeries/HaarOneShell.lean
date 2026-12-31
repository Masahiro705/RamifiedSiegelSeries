module

public import RamifiedSiegelSeries.HaarOuter
public import RamifiedSiegelSeries.StandardSection

/-!
# Rank-one estimates without any support hypothesis

At exact denominator π^r the norm of the character is ‖χ(π)‖^(-r).
The value on either rank-one chart is therefore bounded in terms of
the two Weyl values and this single geometric factor.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory
open scoped Classical

variable {O F : Type*} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [IsFractionRing O F] [IsDiscreteValuationRing O] {π : O}
    {χ : F → ℂ} {f : Block 1 F → ℂ}

theorem norm_char_on_shell (hp : Irreducible π) (hχ : UnitParameter O χ) (h1 : χ 1 = 1)
    {r : ℕ} {y : Sym2 (Fin 1) → F} (hy : y ∈ haarBall F π (r+1) 1)
    (hmin : ∀ s : ℕ, s < r+1 → y ∉ haarBall F π s 1) :
    coordOne y ∉ Set.range (algebraMap O F) ∧
      ‖χ (coordOne y)‖ = (‖χ (algebraMap O F π)‖⁻¹)^(r+1) := by
  have hbad : coordOne y ∉ Set.range (algebraMap O F) := by
    intro h
    apply hmin 0 (Nat.succ_pos _)
    intro i
    rw [pow_zero, one_mul]
    exact (mem_haarLattice_one y).mpr h i
  obtain ⟨a,ha⟩ := hy s(0,0)
  have hu : IsUnit a := by
    by_contra hn
    have hm : a ∈ IsLocalRing.maximalIdeal O := hn
    rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨b,hb⟩ := hm
    apply hmin r (Nat.lt_succ_self _)
    intro i
    rw [Subsingleton.elim i s(0,0)]
    refine ⟨b, mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr
      hp.ne_zero) ?_⟩
    rw [← map_mul, ← hb, ha, pow_succ', mul_assoc]
  have ht := hχ.2 a hu
  rw [ha, hχ.1, norm_mul, hχ.map_pow h1, norm_pow] at ht
  exact ⟨hbad, by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right ht⟩

theorem rankOne_shellBound (hp : Irreducible π) (hχ : UnitParameter O χ) (h1 : χ 1 = 1)
    (hr : AbsoluteRegion π 1 χ) {g : (Sym2 (Fin 1) → F) → ℂ}
    {A B : ℂ} (h₀ : ∀ y ∈ haarLattice O F 1, ‖g y‖ ≤ max ‖A‖ ‖B‖)
    (h₁ : ∀ y, coordOne y ∉ Set.range (algebraMap O F) → g y = χ (coordOne y) * B) :
    ShellBound π g := by
  have ht : 0 < ‖χ (algebraMap O F π)‖ := lt_of_le_of_lt (by positivity) hr
  refine ⟨max ‖A‖ ‖B‖, ‖χ (algebraMap O F π)‖⁻¹,
    le_max_of_le_left (norm_nonneg _), inv_nonneg.mpr ht.le, (inv_mul_lt_one₀ ht).mpr hr, ?_⟩
  intro r y hy hmin
  cases r with
  | zero =>
    rw [pow_zero, mul_one]
    apply h₀ y
    intro i
    simpa only [pow_zero, one_mul] using hy i
  | succ r =>
    obtain ⟨hb, he⟩ := norm_char_on_shell hp hχ h1 hy hmin
    rw [h₁ y hb, norm_mul, he, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

namespace RamifiedSection

theorem one_bound (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hχ : UnitParameter O χ) (hr : AbsoluteRegion π 1 χ) :
    ShellBound π (fun y => f (bigCell ((symEntryEquiv 1 F).symm y))) := by
  refine rankOne_shellBound (A := f (bigCell (symOne 0))) (B := f 1)
    hp hχ hf.char_one hr ?_ ?_
  · intro y hy
    rw [coordinate_symOne, hf.one_cell hp, ite_eq_left ((mem_haarLattice_one _).mp hy)]
    exact le_max_left _ _
  · intro y hy
    rw [coordinate_symOne, hf.one_outside hp hy]

theorem w_bound (hf : RamifiedSection π 1 χ f) (hp : Irreducible π)
    (hχ : UnitParameter O χ) (hr : AbsoluteRegion π 1 χ) :
    ShellBound π (intertwiningKernel f (bigCell (symOne 0))) := by
  refine rankOne_shellBound (A := f 1) (B := f (bigCell (symOne 0)))
    hp hχ hf.char_one hr ?_ ?_
  · intro y hy
    rw [intertwiningKernel, coordinate_symOne, hf.one_product hp]
    split
    · have h : ‖χ (-1)‖ = 1 := by simpa using hχ.2 (-1) (isUnit_one.neg)
      rw [norm_mul, h, one_mul]
      exact le_max_left _ _
    · rename_i hn
      obtain ⟨a,ha⟩ := (mem_haarLattice_one _).mp hy
      have hu : IsUnit a := by
        by_contra hb
        have hm : a ∈ IsLocalRing.maximalIdeal O := hb
        rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
        obtain ⟨b,rfl⟩ := hm
        exact hn ⟨b, ha⟩
      rw [norm_mul, ← ha, hχ.2 a hu, one_mul]
      exact le_max_right _ _
  · intro y hy
    rw [intertwiningKernel, coordinate_symOne, hf.one_product hp]
    exact ite_eq_right (fun ⟨b,hb⟩ => hy ⟨π*b,hb⟩)

end RamifiedSection

end RamifiedSiegelSeries.Local

module

public import RamifiedSiegelSeries.Normalization
public import RamifiedSiegelSeries.Continuation

/-!
# The terminating ₄φ₃ at a complex parameter

The series stops at `min i j`. Only the factors actually occurring in its
two parameter-dependent denominators have to be nonzero. At exceptional
parameters one can use the polynomial expression directly.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset Polynomial

/-- Even kernel with the reversible measure removed. The first factor is
the prefactor, and the sum is the finite balanced ₄φ₃ of base `q⁻²`. -/
def cG (q : ℝ) (u : ℂ) (N i j : ℕ) : ℂ :=
  let b : ℂ := base q
  b ^ (i * j) * (cPoch b (u * grid q j) i * cPoch b (u * grid q i) j) /
    (cPoch b (grid q N / q : ℝ) i * cPoch b (grid q N / q : ℝ) j) *
    ∑ k ∈ range (min i j + 1),
      b ^ k * cPoch b (u * q * grid q N) k * cPoch b (u * q) k *
        cPoch b (grid q i) k * cPoch b (grid q j) k /
      (cPoch b (grid q N) k * cPoch b b k *
        (cPoch b (u * grid q i) k * cPoch b (u * grid q j) k))

private theorem evalComplex_C (u : ℂ) (x : ℝ) : eval₂RingHom Complex.ofRealHom u (C x) = x :=
  eval₂_C Complex.ofRealHom u

theorem ofReal_poch (b x : ℝ) (k : ℕ) : (poch b x k : ℂ) = cPoch b x k := by
  change Complex.ofRealHom (∏ r ∈ range k, (1 - x * b ^ r)) = _
  rw [map_prod]
  simp only [map_sub, map_one, map_mul, map_pow]
  rfl

private theorem cPochPoly_eval (u : ℂ) (b y : ℝ) (k i : ℕ) :
    eval₂RingHom Complex.ofRealHom u (pochPoly b y k i) =
      ∏ r ∈ Ico k i, (1 - u * y * (b : ℂ) ^ r) := by
  have hx : eval₂RingHom Complex.ofRealHom u X = u := eval₂_X Complex.ofRealHom u
  simp only [pochPoly, map_prod, map_sub, map_one, map_mul, hx, evalComplex_C,
    Complex.ofReal_pow, mul_assoc]

private theorem cPochPoly_eval_zero (u : ℂ) (b y : ℝ) (i : ℕ) :
    eval₂RingHom Complex.ofRealHom u (pochPoly b y 0 i) = cPoch b (u * y) i := by
  rw [cPochPoly_eval, Nat.Ico_zero_eq_range]
  rfl

private theorem cPochPoly_cancel (u : ℂ) (b y : ℝ) {k i : ℕ} (hi : k ≤ i) :
    cPoch b (u * y) k * eval₂RingHom Complex.ofRealHom u (pochPoly b y k i) =
      cPoch b (u * y) i := by
  rw [cPochPoly_eval]
  exact prod_range_mul_prod_Ico _ hi

/-- Agreement on the entrywise regular locus. -/
theorem cKernelPoly_eval_entry (q : ℝ) (u : ℂ) (N i j : ℕ) (hq : 1 < q)
    (hu : ∀ r s : ℕ, (r = i ∨ r = j) → s < min i j → u * (grid q r : ℂ) ≠ grid q s)
    (hij : min i j ≤ N) :
    eval₂RingHom Complex.ofRealHom u (kernelPoly q N i j) = cG q u N i j := by
  have hcut : kernelPoly q N i j = ∑ k ∈ range (min i j + 1), hypPoly q N i j k := by
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ hij)) ?_
    intro k _ hk
    rw [mem_range] at hk
    exact ite_eq_right (by omega)
  rw [hcut, map_sum]
  unfold cG
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  rw [mem_range] at hk
  have hki : k ≤ i := by omega
  have hkj : k ≤ j := by omega
  have hne (r : ℕ) (hr : r = i ∨ r = j) :
      cPoch (base q) (u * grid q r) k ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun s hs ↦ ?_
    rw [mem_range] at hs
    rw [← Complex.ofReal_pow, Kernel.base_pow, Complex.ofReal_inv, ← div_eq_mul_inv]
    apply sub_ne_zero.mpr
    intro h
    have hgs := Complex.ofReal_ne_zero.mpr (Kernel.grid_pos hq s).ne'
    exact hu r s hr (by omega) (by simpa using (eq_div_iff hgs).mp h |>.symm)
  rw [hypPoly, ite_eq_left ⟨hki, hkj⟩]
  simp only [map_mul, evalComplex_C, cPochPoly_eval_zero, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, ofReal_poch]
  conv_rhs => rw [mul_div_assoc', ← div_div]
  rw [
    eq_div_iff (mul_ne_zero (hne i (.inl rfl)) (hne j (.inr rfl))),
    ← cPochPoly_cancel u (base q) (grid q j) hki,
    ← cPochPoly_cancel u (base q) (grid q i) hkj, ← mul_assoc u (q : ℂ) (grid q N)]
  simp only [div_eq_mul_inv]
  ring

/-- A single finite set of exclusions suffices for all entries of the block. -/
theorem cKernelPoly_eval (q : ℝ) (u : ℂ) (N i j : ℕ) (hq : 1 < q)
    (hu : ∀ r s : ℕ, r ≤ N → s < N → u * (grid q r : ℂ) ≠ (grid q s : ℂ))
    (hi : i ≤ N) (hj : j ≤ N) :
    eval₂RingHom Complex.ofRealHom u (kernelPoly q N i j) = cG q u N i j := by
  apply cKernelPoly_eval_entry q u N i j hq _ (by omega)
  intro r s hr hs
  exact hu r s (by omega) (by omega)

end RamifiedSiegelSeries

module

public import RamifiedSiegelSeries.SwapPoint

/-!
# Algebra at the two adjacent positions

The square of the common prefactor is a power of the squared Gauss sign.
Only the parity of its exponent survives in the two-point identity.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Finset

variable {n : ℕ} (w : Window n) (p : Params)

private theorem pref_sq (hu : ∀ i, w.u i ^ 2 = 1) (h : ℕ) :
    (w.pref p h) ^ 2 = (p.g ^ 2) ^ (w.number h) := by
  rw [pref,number,← prod_pow,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  split <;> simp [mul_pow,hu]

theorem top_step (hz : p.z ≠ 0) :
    w.top p false w.a + p.q * w.top p false w.b =
    w.top p true w.a + p.q * (w.top p true w.b * p.z⁻¹) := by
  by_cases ho : w.number (w.e+1) % 2 = 1
  · have he : ¬(1 + w.number (w.e+1)) % 2 = 1 := by omega
    simp [top,w.ne.symm,U,V,ho,he,Params.q]
    field_simp
    ring
  · have he : (1 + w.number (w.e+1)) % 2 = 1 := by omega
    simp [top,w.ne.symm,U,V,L,ho,he,Params.q]
    field_simp
    ring

theorem top_pair (hz : p.z ≠ 0) (hg : (p.g ^ 2) ^ 2 = 1) (hu : ∀ i, w.u i ^ 2 = 1) :
    w.top p false w.a * w.top p false w.b + (1 - p.q⁻¹) * p.q⁻¹ * p.g ^ 2 =
    w.top p true w.a * w.top p true w.b * p.z⁻¹ := by
  have hf := w.pref_sq p hu (w.e+1)
  by_cases ho : w.number (w.e+1) % 2 = 1
  · have he : ¬(1 + w.number (w.e+1)) % 2 = 1 := by omega
    have ha : (w.pref p (w.e+1)) ^ 2 = p.g^2 := by
      rw [hf,show w.number (w.e+1) = 2 * (w.number (w.e+1)/2) + 1 by omega,
        pow_succ,pow_mul,hg,one_pow,one_mul]
    simp [top,w.ne.symm,U,V,ho,he]
    rw [← ha]
    ring
  · have he : (1 + w.number (w.e+1)) % 2 = 1 := by omega
    have ha : (w.pref p (w.e+1)) ^ 2 = 1 := by
      rw [hf,show w.number (w.e+1) = 2 * (w.number (w.e+1)/2) by omega,
        pow_mul,hg,one_pow]
    simp [top,w.ne.symm,U,V,L,ho,he,Params.q]
    field_simp
    ring_nf at ha ⊢
    rw [ha,hu]
    ring

end RamifiedSiegelSeries.Insertion.Swap.Window

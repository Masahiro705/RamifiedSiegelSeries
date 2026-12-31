module

public import RamifiedSiegelSeries.InsertionPeakSum
public import RamifiedSiegelSeries.InsertionPeakRatio
public import RamifiedSiegelSeries.InsertionHigher

/-!
# Exact cancellation at the degree bound of the partition sum

Theorem 2.16, with zero-based coordinates. The tied block is [b,b+d);
its first k = b+d-t entries counted from the right would contribute at
the degree bound. The signs v(j) are χ(−αⱼ). The sign product in the
exceptional case has even length, so the common minus sign does not
affect the test. Only the first m entries of the input sequences matter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset Polynomial Cancellation
open scoped ComplexOrder

variable {m t e b d : ℕ} {q : ℝ} {p : Params}

theorem base_ne (hp : Regular p) (t : ℕ) : base p t ≠ 0 := by
  have h := coeff_tail_pos p (fun _ : Fin t ↦ 0) (fun _ ↦ 0) hp.q_gt
  rw [show top (fun _ : Fin t ↦ 0) t = 0 by simp [top]] at h
  exact h.ne'

/-- Factorization by elementary symmetric coefficients after removing the
strictly larger exponents. The term called `base` is positive. -/
theorem coeff_product (p : Params) (a : ℕ → ℕ) (v : ℕ → ℂ)
    (ha : ∀ i j, i ≤ j → j < b+d → a i ≤ a j)
    (ht : b ≤ t) (hl : t ≤ b+d)
    (hb : ∀ l < b, a l < e) (he : ∀ l < d, a (b+l) = e) :
    (poly p (fun i : Fin (b+d) ↦ v i.val) (fun i ↦ a i.val) t).coeff
      (top (fun i : Fin (b+d) ↦ a i.val) t) =
    base p t * correction p e (b+d-t) *
      (run (fun l ↦ factor p a v e t (b+l)) d).coeff (b+d-t) := by
  have hmax (i : Fin (b+d)) (hi : b ≤ i.val) : a i.val = e := by
    simpa only [Nat.add_sub_of_le hi] using he (i.val-b) (by omega)
  have hbound (i : Fin (b+d)) : a i.val ≤ e := by
    rcases lt_or_ge i.val b with hi|hi
    · exact (hb i.val hi).le
    · exact (hmax i hi).le
  rw [coeff_slice p _ hl hbound (fun i hi ↦ hmax i (ht.trans hi))]
  exact sum_formula p _ _ hl le_rfl (fun i j hij ↦ ha _ _ hij j.isLt)
    hbound (fun i hi ↦ hb _ hi) hmax (fun _ _ ↦ ⟨rfl,rfl⟩)

/-- The full cancellation criterion for the coefficient of the upper
bound. It applies to every sorted input and every cut strictly before m.
The interval [b,b+d) is exactly the run at the exponent a(t). -/
theorem coeff_zero_iff (a : ℕ → ℕ) (v : ℕ → ℂ)
    (hq : 1 < q) (hp : p.q = (q:ℂ)) (hpi : p.pi ≠ 0) (hg : p.g^4 = 1)
    (hu : ∀ i < m, v i ^ 2 = 1)
    (ha : ∀ i j, i ≤ j → j < m → a i ≤ a j)
    (hb : b ≤ t) (ht : t < b+d) (hl : b+d ≤ m)
    (hblock : ∀ i < m, a i = a t ↔ b ≤ i ∧ i < b+d) :
    (poly p (fun i : Fin m ↦ v i.val) (fun i ↦ a i.val) t).coeff
      (top (fun i : Fin m ↦ a i.val) t) = 0 ↔
    criterion (fun l ↦ v (b+l)) (count a (a t) b) d (b+d-t) := by
  have hreg : Regular p := by
    refine ⟨?_,hpi,?_⟩
    · rw [hp]
      exact_mod_cast hq
    · intro h
      simp [h] at hg
  have hn (i : ℕ) (hi : i < m) : v i ≠ 0 := by
    intro hz
    simpa [hz] using hu i hi
  have hleft (i : ℕ) (hi : i < b) : a i < a t :=
    lt_of_le_of_ne (ha i t (by omega) (by omega))
      (fun he ↦ hi.not_ge ((hblock i (by omega)).mp he).1)
  have hright (i : ℕ) (hi : b+d ≤ i) (hm : i < m) : a t < a i :=
    lt_of_le_of_ne (ha t i (by omega) hm) (fun he ↦ hi.not_gt ((hblock i hm).mp he.symm).2)
  have he (i : ℕ) (hi : i < d) : a (b+i) = a t :=
    (hblock _ (by omega)).mpr ⟨by omega,by omega⟩
  have hc : correction p (a t) (b+d-t) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (zero_lt_one.trans hreg.q_gt).ne')
  rw [strip a v hreg ha hn ht hl rfl hright,
    coeff_product p a v (fun i j hij hj ↦ ha i j hij (hj.trans_le hl)) hb ht.le hleft he,
    mul_eq_zero, or_iff_right (mul_ne_zero (base_ne hreg _) hc)]
  exact factor_run_iff hq hp hpi hg (fun i hi ↦ hu i (hi.trans_le hl)) he (by omega) (by omega)

end RamifiedSiegelSeries.Insertion.Peak

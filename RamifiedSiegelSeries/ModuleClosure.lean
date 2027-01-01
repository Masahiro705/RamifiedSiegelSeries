module

public import RamifiedSiegelSeries.ModuleDescent

/-! # Passing the coefficient conditions to finite polynomial combinations -/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule
open Polynomial Finset
variable {n : ℕ} {q G : ℂ} {u v : Row} {M : Submodule ℂ[X] Row}

theorem low_span {s : Set Row} (h : ∀ v ∈ s, Low n v) (hu : u ∈ Submodule.span ℂ[X] s) :
    Low n u := by
  induction hu using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact fun _ => dvd_zero _
  | add _ _ _ _ ih jh => exact fun t => dvd_add (ih t) (jh t)
  | smul a _ _ ih => exact fun t => dvd_mul_of_dvd_right (ih t) a

theorem support_span {s : Set Row} (h : ∀ v ∈ s, Supported n v)
    (hu : u ∈ Submodule.span ℂ[X] s) : Supported n u := by
  induction hu using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact fun _ _ => rfl
  | add _ _ _ _ ih jh => exact fun t ht => by simp [ih t ht, jh t ht]
  | smul _ _ _ ih => exact fun t ht => by simp [ih t ht]

theorem vanish_span {s : Set Row} (h : ∀ v ∈ s, Vanish q G n v)
    (hu : u ∈ Submodule.span ℂ[X] s) : Vanish q G n u := by
  induction hu using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => intro r a hr hn ha x y hx hy; simp
  | add _ _ _ _ ih jh =>
    intro r a hr hn ha x y hx hy
    simp only [Pi.add_apply, eval_add, add_mul, sum_add_distrib,
      ih r a hr hn ha x y hx hy, jh r a hr hn ha x y hx hy, zero_add]
  | smul b _ _ ih =>
    intro r a hr hn ha x y hx hy
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, mul_assoc, ← mul_sum,
      ih r a hr hn ha x y hx hy, mul_zero]

theorem sat_span {s : Set Row} (a : ℂ[X]) (h : ∀ v ∈ s, Sat M (a • v))
    (hu : u ∈ Submodule.span ℂ[X] s) : Sat M (a • u) := by
  induction hu using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact sat_of_mem (by simp)
  | add _ _ _ _ ih jh => rw [smul_add]; exact sat_add ih jh
  | smul b _ _ ih => rw [smul_comm]; exact sat_smul b ih

end RamifiedSiegelSeries.Local.SiegelModule

module

public import RamifiedSiegelSeries.MergeSplit
public import RamifiedSiegelSeries.InsertionPeakSum

/-! # The highest block above an arbitrary configuration of smaller depths -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Peak
open Finset

variable {m b e t j : ℕ} {a : ℕ → ℕ} {v : ℕ → ℂ} (p : Params)

theorem merge_put_factor {k r : ℕ} {A : Fin (m+1) → ℕ} {i : Fin (m+1)} {u : Fin (m+1) → ℂ}
    {c : Config m} (hc : c ∈ merge (A ∘ i.succAbove) t e i.val k)
    (hA : ∀ l, A l ≤ e) (ha : Monotone A) (hi : A i = e) (hr : m = r+k)
    (h : ∀ l, l.val ≤ i.val → A l = a l.val ∧ u l = v l.val) :
    weight p A u (put i c t e) t = weight p (A ∘ i.succAbove) (u ∘ i.succAbove) c t *
      p.T^(e+1) * (p.q^e)^k * factor p a v e r i.val := by
  obtain ⟨hc,hx,_⟩ := mem_merge.mp hc
  rw [weight_put_bounded _ _ ⟨hc,hx⟩ hA ha hi, before_eq _ (fun l hl ↦ h l hl.le),
    prior_eq (fun l hl ↦ (h l hl.le).1), (h i le_rfl).2, factor,
    show (p.q ^ e) ^ m = (p.q ^ e) ^ r * (p.q ^ e) ^ k by rw [hr,pow_add]]
  rw [show p.pi * p.T * p.q = p.T * (p.pi * p.q) by ring,mul_pow p.T]
  ring

def capped (a : ℕ → ℕ) (v : ℕ → ℂ) (m t e : ℕ) : ℂ :=
  ∑ c ∈ domain (fun i : Fin m => a i.val) t with ∀ l, c.x t l ≤ e,
    weight p (fun i => a i.val) (fun i => v i.val) c t

/-- Below the maximal depth no sign of a unit of exponent e can occur. -/
theorem base_merge {A : Fin m → ℕ} {u : Fin m → ℂ}
    (he : ∀ i, b ≤ i.val → A i = e) (he' : ∀ i, b ≤ i → i < m → a i = e)
    (h : ∀ i, i.val < b → A i = a i.val ∧ u i = v i.val) :
    (∑ c ∈ merge A t e j 0, weight p A u c t) = capped p a v m t e := by
  have hA : A = fun i => a i.val := funext fun i => by
    rcases lt_or_ge i.val b with hi|hi
    · exact (h i hi).1
    exact (he i hi).trans (he' _ hi i.isLt).symm
  rw [merge_zero,capped,← hA]
  apply sum_congr rfl
  intro c hc
  have hx := (mem_filter.mp hc).2
  unfold weight
  congr 1
  apply prod_congr rfl
  intro i _
  have hm := hx i
  have hf : fixed p A u i (c.x t i) =
      fixed p A (fun l => v l.val) i (c.x t i) := by
    dsimp only [fixed]
    congr 1
    · apply prod_congr rfl
      intro l _
      rcases lt_or_ge l.val b with hl|hl
      · rw [(h l hl).2]
      simp [J,he l hl,Nat.sub_eq_zero_of_le hm]
    · rcases lt_or_ge i.val b with hi|hi
      · rw [(h i hi).2]
      simp [he i hi,hm]
  simp only [row,point,hf]

end RamifiedSiegelSeries.Insertion.Peak

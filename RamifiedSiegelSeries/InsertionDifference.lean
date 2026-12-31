module

public import RamifiedSiegelSeries.InsertionWeights
public import Mathlib.Tactic.FieldSimp

/-!
# One and two steps at the largest exponent

The one-step comparison uses the same coordinates on both sides, even
when one old exponent exceeds the old last exponent by one. The last
column contributes nothing to the earlier rows. If the last index belongs
to a transposition, its partner imposes the stronger bound. This leaves
two fibres of the insertion map. No restriction on `t` is necessary.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset

variable (p : Params) {m t a d : ℕ}
variable {A : Fin m → ℕ} (u : Fin m → ℂ) (v : ℂ)
variable {C : Config (m+1)}

/-- All terms with the last index fixed at depth `d+1`. -/
def fibre (A : Fin m → ℕ) (t a d : ℕ) : Finset (Config (m+1)) :=
  (domain (extend A a) t).filter fun c ↦
    c.s (Fin.last m) = Fin.last m ∧ c.x t (Fin.last m) = d+1

theorem fibre_sum (t : ℕ) (hz : p.z ≠ 0) (hA : ∀ i, A i ≤ d+1) (hd : d ≤ a) :
    (∑ C ∈ fibre A t a d, weight p (extend A a) (extend u v) C t) =
      P p A u (d+1) * (if d+1 ≤ a then U p (r A (d+1)) else V p (r A (d+1)) v) *
        series p A u t := by
  unfold series
  rw [mul_sum]
  symm
  apply sum_bij (fun c _ ↦ ins c t d)
  · intro c hc
    simp [fibre, admissible_ins hd, mem_domain.mp hc]
  · exact fun _ _ _ _ he ↦ ins_injective t d he
  · intro C hC
    simp only [fibre, mem_filter, mem_domain] at hC
    obtain ⟨c, hc, he⟩ := delete_last hC.1 hC.2.1 hC.2.2
    exact ⟨c, mem_domain.mpr hc, he⟩
  · exact fun _ hc ↦ (weight_ins p u v hz (mem_domain.mp hc) hA hd).symm

private theorem transposition_bound (h : Admissible (extend A a) t C)
    (hA : ∀ i, A i ≤ a+1) (hs : C.s (Fin.last m) ≠ Fin.last m) :
    C.x t (Fin.last m) ≤ a+1 := by
  have hp : C.s (Fin.last m) < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hs
  have hx := h.strict (C.s (Fin.last m)) (by rwa [h.invol])
  have he : C.x t (C.s (Fin.last m)) = C.x t (Fin.last m) := by
    simp [Config.x, h.stable]
  rw [he] at hx
  apply hx.trans
  generalize C.s (Fin.last m) = j
  cases j using Fin.lastCases <;> simp [hA]

private theorem rho_unchanged (h : Admissible (extend A a) t C) (hA : ∀ i, A i ≤ a+1)
    (i j : Fin (m+1)) :
    rho p (extend A (a+1)) C t i j = rho p (extend A a) C t i j := by
  cases j using Fin.lastCases with
  | cast j => simp [rho]
  | last =>
    by_cases hf : i = Fin.last m ∧ C.s i = i
    · simp only [rho, ite_eq_left hf]
    have hh : C.x t i ≤ a + (if i < Fin.last m then 1 else 0) +
        (if C.s i < Fin.last m then 1 else 0) := by
      cases i using Fin.lastCases with
      | last =>
        have hs : C.s (Fin.last m) ≠ Fin.last m := by simpa using hf
        have hl := lt_of_le_of_ne (Fin.le_last _) hs
        simpa [hl] using transposition_bound h hA hs
      | cast i =>
        have hb := h.bound i.castSucc
        rw [extend_old] at hb
        have ha := hA i
        rw [ite_eq_left (Fin.castSucc_lt_last i)]
        split
        · omega
        · have hs : C.s i.castSucc = Fin.last m := by
            exact le_antisymm (Fin.le_last _) (le_of_not_gt (by assumption))
          have hk := h.strict i.castSucc (by rw [hs]; exact Fin.castSucc_lt_last _)
          rw [extend_old] at hk
          omega
    simp only [rho, ite_eq_right hf, extend_last, Nat.sub_eq_zero_of_le hh, pow_zero]
    rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]

private theorem fixed_unchanged {h : ℕ} (hh : h ≤ a) :
    fixed p (extend A (a+1)) (extend u v) (Fin.last m) h =
    fixed p (extend A a) (extend u v) (Fin.last m) h := by
  have he (j : Fin (m+1)) :
      J (extend A (a+1)) (Fin.last m) j h = J (extend A a) (Fin.last m) j h := by
    cases j using Fin.lastCases <;> simp [J]
  unfold fixed
  simp [he, hh, hh.trans (Nat.le_succ a)]

/-- On the common domain only the old boundary at a fixed last index can change. -/
theorem weight_unchanged (h : Admissible (extend A a) t C) (hA : ∀ i, A i ≤ a+1)
    (hout : ¬ (C.s (Fin.last m) = Fin.last m ∧ C.x t (Fin.last m) = a+1)) :
    weight p (extend A (a+1)) (extend u v) C t = weight p (extend A a) (extend u v) C t := by
  unfold weight
  congr 1
  apply prod_congr rfl
  intro i _
  have hp : point p (extend A (a+1)) (extend u v) C t i =
      point p (extend A a) (extend u v) C t i := by
    cases i using Fin.lastCases with
    | last =>
      by_cases hs : C.s (Fin.last m) = Fin.last m
      · have hb := h.bound (Fin.last m)
        rw [extend_last] at hb
        have hn : C.x t (Fin.last m) ≠ a+1 := fun he ↦ hout ⟨hs, he⟩
        have hl : C.x t (Fin.last m) ≤ a := by omega
        simp [point, hs, fixed_unchanged p u v hl]
      · simp [point, hs]
    | cast i =>
      have hb := h.bound i.castSucc
      rw [extend_old] at hb
      have hh := hb.trans (Nat.succ_le_succ (hA i))
      simp [point, fixed_old p u v i _ hh, fixed_old p u v i _ (hh.trans (Nat.le_succ _))]
  simp only [row, hp, rho_unchanged p h hA]

private theorem common_domain (hA : ∀ i, A i ≤ a+1) (t : ℕ) :
    ((domain (extend A (a+1)) t).filter (fun c ↦
      ¬ (c.s (Fin.last m) = Fin.last m ∧ c.x t (Fin.last m) = a+1+1))) =
    domain (extend A a) t := by
  ext C
  rw [mem_filter, mem_domain, mem_domain]
  constructor
  · rintro ⟨h, hout⟩
    refine ⟨h.invol, h.stable, h.tail, h.packed, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hb := h.bound i
      cases i using Fin.lastCases with
      | cast i => simpa using hb
      | last =>
        rw [extend_last] at hb ⊢
        by_contra! hg
        have hmax : ∀ i, extend A (a+1) i ≤ a+1 := by
          intro j
          cases j using Fin.lastCases <;> simp [hA]
        have hx : C.x t (Fin.last m) = a+1+1 := by omega
        exact hout ⟨(at_maximum h hmax _ hx).2, hx⟩
    · cases i using Fin.lastCases with
      | cast i => simpa using h.strict i.castSucc
      | last => exact fun hl ↦ False.elim ((Fin.le_last _).not_gt hl)
  · intro h
    refine ⟨⟨h.invol, h.stable, h.tail, h.packed, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · have hb := h.bound i
      cases i using Fin.lastCases with
      | cast i => simpa using hb
      | last => rw [extend_last] at hb ⊢; omega
    · cases i using Fin.lastCases with
      | cast i => simpa using h.strict i.castSucc
      | last => exact fun hl ↦ False.elim ((Fin.le_last _).not_gt hl)
    · have hb := h.bound (Fin.last m)
      rw [extend_last] at hb
      omega

private theorem separate (t a d : ℕ) (A : Fin m → ℕ) (f : Config (m+1) → ℂ) :
    (∑ C ∈ domain (extend A a) t, f C) =
    (∑ C ∈ fibre A t a d, f C) +
    ∑ C ∈ domain (extend A a) t with
      ¬ (C.s (Fin.last m) = Fin.last m ∧ C.x t (Fin.last m) = d+1), f C :=
  (sum_filter_add_sum_filter_not _ _ _).symm

/-- One-step formula (11.1), with new last exponent `a+1`. -/
theorem one_step (t : ℕ) (hz : p.z ≠ 0) (hA : ∀ i, A i ≤ a+1) :
    series p (extend A (a+1)) (extend u v) t - series p (extend A a) (extend u v) t =
      (P p A u (a+1) * (U p (r A (a+1)) - V p (r A (a+1)) v) +
        P p A u (a+2) * V p (r A (a+2)) v) * series p A u t := by
  have he : fibre A t (a+1) a = fibre A t a a := by
    unfold fibre
    rw [← common_domain hA t, filter_filter]
    ext c
    simp only [mem_filter]
    grind
  have hA' (i : Fin m) := (hA i).trans (Nat.le_succ (a+1))
  have hc := common_domain hA t
  have heq := sum_congr (s₁ := (domain (extend A a) t).filter (fun C ↦
      ¬ (C.s (Fin.last m) = Fin.last m ∧ C.x t (Fin.last m) = a+1))) rfl
      (fun _ h ↦ weight_unchanged p u v (mem_domain.mp (mem_filter.mp h).1) hA (mem_filter.mp h).2)
  unfold series
  rw [separate t (a+1) (a+1), hc, separate t a a, separate t a a, ← he, heq,
      fibre_sum p u v t hz hA' le_rfl, fibre_sum p u v t hz hA (Nat.le_succ a),
      he, fibre_sum p u v t hz hA le_rfl]
  simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, series]
  ring

theorem P_add_two (hpi : p.pi ^ 2 = 1) (hA : ∀ i, A i ≤ d) :
    P p A u (d+2) = P p A u d * p.q ^ (m+2) * p.T ^ 2 := by
  have hpar (i : Fin m) : (d+2 - A i) % 2 = (d - A i) % 2 := by
    have := hA i
    omega
  unfold P
  simp only [hpar, Params.q, pow_add (p.pi * p.T) d 2, mul_pow p.pi p.T 2, hpi,
    show (∑ i, A i) + (d+2)*(m+2) = ((∑ i, A i) + d*(m+2)) + 2*(m+2) by ring,
    pow_add p.z (_ + _ * _) (2 * (m+2)), pow_mul p.z 2]
  ring

/-- The coefficient (1.3) in uncentred spectral variable `T`. -/
def coefficient (A : Fin m → ℕ) (a : ℕ) : ℂ :=
  P p A u (a+1) *
      (if r A (a+1) % 2 = 1 then 1 - p.q ^ (m+1) * p.T ^ 2
        else L p v * (p.q ^ (m+2) * p.T ^ 2 - 1)) +
    P p A u (a+2) * U p (r A (a+2))

/-- The two-step formula (1.2), including arbitrary ties and the empty domain `m < t`. -/
theorem two_step (t : ℕ) (hz : p.z ≠ 0) (hpi : p.pi ^ 2 = 1) (hA : ∀ i, A i ≤ a) :
    series p (extend A (a+2)) (extend u v) t - series p (extend A a) (extend u v) t =
      coefficient p u v A a * series p A u t := by
  have h1 (i : Fin m) := (hA i).trans (Nat.le_succ a)
  have h2 (i : Fin m) := (h1 i).trans (Nat.le_succ (a+1))
  have hr : r A (a+1+2) = r A (a+1) := by
    have hpar (i : Fin m) : (a+1+2 - A i) % 2 = (a+1 - A i) % 2 := by
      have := hA i
      omega
    simp only [r, hpar]
  rw [← sub_add_sub_cancel _ (series p (extend A (a+1)) (extend u v) t),
    one_step p u v t hz h2, one_step p u v t hz h1, P_add_two p u hpi h1, hr, coefficient]
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  by_cases ho : r A (a+1) % 2 = 1
  · simp only [U, V, ho, ite_true, pow_succ p.q (m+1)]
    field_simp
    ring
  · simp only [U, V, ho, ite_false]
    ring

end RamifiedSiegelSeries.Insertion

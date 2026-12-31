module

public import RamifiedSiegelSeries.InsertionDegree

public import Mathlib.Tactic.LinearCombination
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset Polynomial

/-! A tied maximum when there is one negative index. Insert that index in
any coordinate, preserving order on the remaining tail. -/

variable {m e : ℕ} {A : Fin (m+1) → ℕ}
variable {c : Config m} {i : Fin (m+1)}

def atIndex (i : Fin (m+1)) (c : Config m) (e : ℕ) : Config (m+1) :=
  ⟨i.insertNth i (fun j ↦ i.succAbove (c.s j)), i.insertNth (m+e) c.b⟩

@[simp] theorem at_s : (atIndex i c e).s i = i := by simp [atIndex]
@[simp] theorem at_b : (atIndex i c e).b i = m+e := by simp [atIndex]
@[simp] theorem at_s' (j : Fin m) :
    (atIndex i c e).s (i.succAbove j) = i.succAbove (c.s j) := by simp [atIndex]
@[simp] theorem at_b' (j : Fin m) :
    (atIndex i c e).b (i.succAbove j) = c.b j := by simp [atIndex]
@[simp] theorem at_x : (atIndex i c e).x m i = e+1 := by simp [Config.x]; omega

def Tail (c : Config m) : Prop := Admissible (fun _ ↦ 0) m c

theorem Tail.lt (h : Tail c) (j : Fin m) : c.b j < m := by
  have he : (∑ j, if c.b j < m then 1 else 0) = ∑ _ : Fin m, 1 := by
    rw [h.tail]
    simp
  have hi := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin m))) ↦
    show (if c.b j < m then 1 else 0) ≤ 1 by split <;> omega)).mp he j (mem_univ _)
  split at hi <;> omega

theorem Tail.zero (h : Tail c) (j : Fin m) : c.x m j = 0 := by
  have := h.lt j
  unfold Config.x
  omega

theorem Tail.old (h : Tail c) (j : Fin m) : (atIndex i c e).x m (i.succAbove j) = 0 := by
  simpa [Config.x] using h.zero j

theorem at_admissible (hi : A i = e) :
    Admissible A m (atIndex i c e) ↔ Tail c := by
  constructor
  · intro h
    have ht := h.tail
    rw [Fin.sum_univ_succAbove _ i] at ht
    have ht' : (∑ j, if c.b j < m then 1 else 0) = m := by simpa using ht
    have hx (j : Fin m) : c.x m j = 0 := by
      have he : (∑ j, if c.b j < m then 1 else 0) = ∑ _ : Fin m, 1 := by rw [ht']; simp
      have hj := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin m))) ↦
        show (if c.b j < m then 1 else 0) ≤ 1 by split <;> omega)).mp he j (mem_univ _)
      unfold Config.x
      split at hj <;> omega
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ht', ?_, by simp [hx], by simp [hx]⟩
    · simpa using h.invol (i.succAbove j)
    · simpa using h.stable (i.succAbove j)
    · intro j hj l hl
      obtain ⟨k, hk⟩ := h.packed (i.succAbove j) (by simpa) l (by simpa)
      by_cases he : k = i
      · subst k; rw [at_b] at hk; omega
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
      exact ⟨k, by simpa using hk⟩
  · intro h
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · cases j using Fin.succAboveCases i <;> simp [h.invol _]
    · cases j using Fin.succAboveCases i <;> simp [h.stable]
    · rw [Fin.sum_univ_succAbove _ i]; simpa using h.tail
    · intro j
      cases j using Fin.succAboveCases i
      · simp
      · rename_i j
        simp only [at_b']
        intro hj l hl
        obtain ⟨k, hk⟩ := h.packed j hj l hl
        exact ⟨i.succAbove k, by simpa⟩
    · cases j using Fin.succAboveCases i <;> simp [h.old, hi]
    · cases j using Fin.succAboveCases i <;> simp [h.old]

theorem extract {C : Config (m+1)} (h : Admissible A m C) (hA : ∀ j, A j ≤ e)
    (hi : C.x m i = e+1) : ∃ c, Tail c ∧ atIndex i c e = C := by
  obtain ⟨he, hs⟩ := at_maximum h hA i hi
  have hn (j : Fin m) : C.s (i.succAbove j) ≠ i := by
    intro hk
    exact i.succAbove_ne j (h.invol.injective (hk.trans hs.symm))
  choose s hS using fun j ↦ Fin.exists_succAbove_eq (hn j)
  let c : Config m := ⟨s, fun j ↦ C.b (i.succAbove j)⟩
  have hc : atIndex i c e = C := by
    apply Config.ext <;> funext j <;> cases j using Fin.succAboveCases i
    · exact at_s.trans hs.symm
    · exact (at_s' _).trans (hS _)
    · rw [at_b]; unfold Config.x at hi; omega
    · exact at_b' _
  exact ⟨c, (at_admissible he).mp (by rw [hc]; exact h), hc⟩


variable (p : Params) (u : Fin (m+1) → ℂ)

private theorem unique_active {C : Config (m+1)} (h : Admissible A m C)
    (hx : level C m = e+1) : ∃ i, C.x m i = e+1 := by
  have hn : ∃ i, ¬ C.b i < m := by
    by_contra! hb
    have ht := h.tail
    simp [hb] at ht
  obtain ⟨i, hi⟩ := hn
  have ht := h.tail
  rw [Fin.sum_univ_succAbove _ i, ite_eq_right hi, zero_add] at ht
  have hs : (∑ j, if C.b (i.succAbove j) < m then 1 else 0) = ∑ _ : Fin m, 1 := by
    rw [ht]; simp
  have hz (j : Fin m) : C.x m (i.succAbove j) = 0 := by
    have hj := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin m))) ↦
      show (if C.b (i.succAbove j) < m then 1 else 0) ≤ 1 by split <;> omega)).mp hs j (mem_univ _)
    unfold Config.x
    split at hj <;> omega
  rw [level, Fin.sum_univ_succAbove _ i] at hx
  exact ⟨i, by simpa [hz] using hx⟩

theorem coeff_single (hA : ∀ j, A j ≤ e) :
    (poly p u A m).coeff (e+1) =
    ∑ i : Fin (m+1) with A i = e, ∑ c ∈ domain (fun _ : Fin m ↦ 0) m,
      weight {p with T := 1} A u (atIndex i c e) m := by
  rw [poly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [← sum_filter, ← sum_product']
  symm
  apply sum_bij (fun x _ ↦ atIndex x.1 x.2 e)
  · rintro ⟨i,c⟩ hx
    simp only [mem_product, mem_filter, mem_domain] at hx
    have ht : Tail c := hx.2
    simp only [mem_filter, mem_domain, (at_admissible hx.1.2).mpr ht, true_and]
    rw [level, Fin.sum_univ_succAbove _ i]
    simp [ht.old]
  · rintro ⟨i,c⟩ hx ⟨j,b⟩ _ he
    have ht : Tail c := mem_domain.mp (mem_product.mp hx).2
    change atIndex i c e = atIndex j b e at he
    have hij : j = i := by
      by_contra hj
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
      have hh : (atIndex i c e).x m (i.succAbove k) = 0 := ht.old _
      rw [he, hk, at_x] at hh
      omega
    subst j
    have hcb : c = b := by
      apply Config.ext <;> funext k
      · simpa using congrArg (fun C ↦ C.s (i.succAbove k)) he
      · simpa using congrArg (fun C ↦ C.b (i.succAbove k)) he
    rw [hcb]
  · intro C hC
    simp only [mem_filter, mem_domain] at hC
    obtain ⟨j, hj⟩ := unique_active hC.1 hC.2.symm
    obtain ⟨c, hc, he⟩ := extract hC.1 hA hj
    exact ⟨(j,c), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (at_maximum hC.1 hA j hj).1⟩,
      mem_domain.mpr hc⟩, he⟩
  · exact fun _ _ ↦ rfl

private theorem tail_at :
    tailWeight p (atIndex i c e) m = tailWeight p c m := by
  unfold tailWeight
  congr 1
  apply prod_congr rfl
  intro l hl
  replace hl := mem_range.mp hl
  have he : (∃ j, (atIndex i c e).b j = l) ↔ ∃ j, c.b j = l := by
    constructor
    · rintro ⟨j, hj⟩
      cases j using Fin.succAboveCases i
      · rw [at_b] at hj; omega
      · exact ⟨_, (at_b' _).symm.trans hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨i.succAbove j, by simpa⟩
  unfold tailFactor
  rw [Fin.sum_univ_succAbove _ i]
  simp [he, show ¬ m+e ≤ l by omega]

private theorem old_row (h : Tail c) (j : Fin m) :
    row p A u (atIndex i c e) m (i.succAbove j) =
    row p (fun _ ↦ 0) (fun _ ↦ 0) c m j *
      (if j.castSucc < i then 1 else p.q ^ e) := by
  have hb : c.b j ≠ m + e := by have := h.lt j; omega
  have hr (k : Fin (m+1)) : rho p A (atIndex i c e) m (i.succAbove j) k = 1 := by
    simp [rho, h.old]
  have hr' (k : Fin m) : rho p (fun _ ↦ 0) c m j k = 1 := by simp [rho, h.zero]
  unfold row
  rw [Fin.prod_univ_succAbove _ i]
  have hpoint : point p A u (atIndex i c e) m (i.succAbove j) =
      point p (fun _ ↦ 0) (fun _ ↦ 0) c m j := by
    simp [point, h.old, h.zero, Fin.succAbove_lt_succAbove_iff]
  have hpair (k : Fin m) : pair p (atIndex i c e) m (i.succAbove j) (i.succAbove k) =
      pair p c m j k := by simp [pair, h.old, h.zero, Fin.succAbove_lt_succAbove_iff]
  have hp : pair p (atIndex i c e) m (i.succAbove j) i =
      (if j.castSucc < i then 1 else p.q ^ e) := by
    by_cases hj : j.castSucc < i
    · simp [pair, Fin.lt_succAbove_iff_le_castSucc, hj, hj.not_ge]
    · simp [pair, Fin.lt_succAbove_iff_le_castSucc, hj, le_of_not_gt hj, hb, h.old]
  simp only [hpoint, hpair, hp, hr, hr', h.old, h.zero, pow_zero, one_mul, mul_one]
  ac_rfl


def prior (A : Fin (m+1) → ℕ) (e : ℕ) (i : Fin (m+1)) : ℕ :=
  ∑ j : Fin m, if j.castSucc < i ∧ (e+1 - A j.castSucc) % 2 = 1 then 1 else 0

def before (A : Fin (m+1) → ℕ) (e : ℕ) (j : Fin m) : ℂ :=
  (if (e+1 - A j.castSucc) % 2 = 1 then p.g * u j.castSucc else 1) *
    (p.q ^ (e+1) * p.z⁻¹ ^ (e+1 - A j.castSucc))

private theorem cross (h : Tail c) (ha : Monotone A) (hi : A i = e) (j : Fin m) :
    (if J A i (i.succAbove j) (e+1) then p.g * u (i.succAbove j) else 1) *
      (pair p (atIndex i c e) m i (i.succAbove j) * rho p A (atIndex i c e) m i (i.succAbove j)) *
      (if j.castSucc < i then 1 else p.q ^ e) =
    if j.castSucc < i then before p u A e j else p.q ^ e := by
  have hb : ¬ m+e < c.b j := by have := h.lt j; omega
  have he : m+e ≠ c.b j := by have := h.lt j; omega
  by_cases hj : j.castSucc < i
  · have hl := (Fin.succAbove_lt_iff_castSucc_lt i j).mpr hj
    have hk : A (i.succAbove j) < e+1 := by have := ha hl.le; omega
    simp [pair, rho, h.old, hb, he, hl, hl.not_gt, hl.ne', J, hl.ne, hk, hj, before]
    simp [Fin.succAbove_of_castSucc_lt i j hj]
  · have hl := (Fin.lt_succAbove_iff_le_castSucc i j).mpr (le_of_not_gt hj)
    have hk : e+1 ≤ A (i.succAbove j)+1+1 := by have := ha hl.le; omega
    simp [pair, rho, hl, hl.not_gt, hl.ne, J, hj, Nat.sub_eq_zero_of_le hk,
      not_lt.mpr (show e+1 ≤ A (i.succAbove j)+2 from hk)]

theorem weight_at (h : Tail c) (ha : Monotone A) (hi : A i = e) :
    weight p A u (atIndex i c e) m =
      weight p (fun _ ↦ 0) (fun _ ↦ 0) c m * (p.pi * p.T * p.q) ^ (e+1) *
        V p (prior A e i) (u i) *
        ∏ j : Fin m, if j.castSucc < i then before p u A e j else p.q ^ e := by
  have hp : point p A u (atIndex i c e) m i =
      (∏ j, if J A i (i.succAbove j) (e+1) then p.g * u (i.succAbove j) else 1) *
        V p (prior A e i) (u i) := by
    have hk : (∑ j, if J A i j (e+1) then 1 else 0) = prior A e i := by
      rw [Fin.sum_univ_succAbove _ i, prior]
      simp only [show J A i i (e+1) = false by simp [J], Bool.false_eq_true, ite_false, zero_add]
      apply sum_congr rfl
      intro j _
      by_cases hj : j.castSucc < i
      · have hl := (Fin.succAbove_lt_iff_castSucc_lt i j).mpr hj
        have ht : A (i.succAbove j) < e+1 := by have := ha hl.le; omega
        simp [J, hl.ne, hl.not_gt, ht, hj]
        simp [Fin.succAbove_of_castSucc_lt i j hj]
      · have hl := (Fin.lt_succAbove_iff_le_castSucc i j).mpr (le_of_not_gt hj)
        have ht : e+1 ≤ A (i.succAbove j)+2 := by have := ha hl.le; omega
        simp [J, hl, not_lt.mpr ht, hj]
    simp only [point, at_s, at_x, ite_true, Nat.succ_ne_zero, ite_false, fixed, hk, hi,
      Nat.not_succ_le_self]
    rw [Fin.prod_univ_succAbove _ i]
    simp [show J A i i (e+1) = false by simp [J]]
  rw [weight, tail_at, Fin.prod_univ_succAbove _ i,
    prod_congr rfl (fun j _ ↦ old_row p u h j), prod_mul_distrib, row, at_x, hp,
    Fin.prod_univ_succAbove _ i]
  have hn : pair p (atIndex i c e) m i i * rho p A (atIndex i c e) m i i = 1 := by
    simp [pair, rho]
  rw [hn, one_mul, weight, prod_congr rfl (fun j _ ↦ (cross p u h ha hi j).symm),
    prod_mul_distrib]
  simp only [prod_mul_distrib]
  ring


private theorem prior_next {j : Fin (m+1)} (hj : j.val = i.val + 1) (hi : A i = e) :
    prior A e j = prior A e i + 1 := by
  let k : Fin m := ⟨i.val, by omega⟩
  have hk : k.castSucc = i := Fin.ext rfl
  have hl : i < j := by omega
  unfold prior
  rw [← sum_erase_add _ _ (mem_univ k), ← sum_erase_add _ (fun l : Fin m ↦
    if l.castSucc < i ∧ (e + 1 - A l.castSucc) % 2 = 1 then 1 else 0) (mem_univ k)]
  have he : (e+1 - e) % 2 = 1 := by omega
  simp only [hk, hl, hi, he, and_true, ite_true, lt_self_iff_false, ite_false, add_zero]
  congr 1
  apply sum_congr rfl
  intro l hl'
  have hn := (mem_erase.mp hl').1
  have hn' : l.val ≠ i.val := fun heq ↦ hn (Fin.ext heq)
  simp only [show l.castSucc < j ↔ l.castSucc < i by change l.val < j.val ↔ l.val < i.val; omega]

theorem adjacent_cancel {j : Fin (m+1)} (hj : j.val = i.val + 1)
    (hi : A i = e) (hj' : A j = e) (ha : Monotone A)
    (hr : prior A e i % 2 = 0) (h : Tail c) :
    weight p A u (atIndex i c e) m + weight p A u (atIndex j c e) m = 0 := by
  let k : Fin m := ⟨i.val, by omega⟩
  have hk : k.castSucc = i := Fin.ext rfl
  have hl : i < j := by omega
  have hpr : prior A e j % 2 = 1 := by rw [prior_next hj hi]; omega
  let F := fun (a : Fin (m+1)) (b : Fin m) ↦
    if b.castSucc < a then before p u A e b else p.q ^ e
  have hprod : (∏ l ∈ univ.erase k, F j l) = ∏ l ∈ univ.erase k, F i l := by
    apply prod_congr rfl
    intro l hl'
    have hn := (mem_erase.mp hl').1
    have hn' : l.val ≠ i.val := fun heq ↦ hn (Fin.ext heq)
    simp only [F, show l.castSucc < j ↔ l.castSucc < i by change l.val < j.val ↔ l.val < i.val; omega]
  rw [weight_at p u h ha hi, weight_at p u h ha hj',
      ← prod_erase_mul _ (F i) (mem_univ k), ← prod_erase_mul _ (F j) (mem_univ k), hprod]
  have hk1 : F i k = p.q ^ e := by simp [F, hk]
  have hk2 : F j k = (p.g * u i) * (p.q ^ (e+1) * p.z⁻¹) := by
    simp [F, hk, hl, before, hi]
  rw [hk1, hk2]
  simp only [V, hr, hpr, Nat.zero_ne_one, ite_false, ite_true, L, pow_succ p.q e]
  have hq : p.q * p.q⁻¹ * p.z⁻¹ = p.z⁻¹ := by
    by_cases hz : p.z = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ (show p.q ≠ 0 from pow_ne_zero 2 hz), one_mul]
  generalize (∏ l ∈ univ.erase k, F i l) = X
  generalize weight p (fun _ ↦ 0) (fun _ ↦ 0) c m * (p.pi * p.T * p.q) ^ (e+1) = Y
  linear_combination -Y * X * p.q ^ e * p.g * u i * hq

private theorem cancel_suffix (h : Tail c) (ha : Monotone A)
    (b k : ℕ) (hlen : m+1 = b + 2*k)
    (hmax : ∀ j, b ≤ j.val → A j = e)
    (heven : ∀ j, j.val = b → prior A e j % 2 = 0) :
    (∑ j : Fin (m+1) with b ≤ j.val, weight p A u (atIndex j c e) m) = 0 := by
  induction k generalizing b with
  | zero =>
    apply sum_eq_zero
    intro j hj
    have := (mem_filter.mp hj).2
    omega
  | succ k ih =>
    let x : Fin (m+1) := ⟨b, by omega⟩
    let y : Fin (m+1) := ⟨b+1, by omega⟩
    have hx : x.val = b := rfl
    have hy : y.val = b+1 := rfl
    have hx' := hmax x (by omega)
    have hy' := hmax y (by omega)
    have hp := heven x hx
    have hr : ∀ j, j.val = b+2 → prior A e j % 2 = 0 := by
      intro j hj
      rw [prior_next (i := y) (by omega) hy', prior_next (i := x) (by omega) hx']
      omega
    have hs := ih (b+2) (by omega) (fun j hj ↦ hmax j (by omega)) hr
    let s := univ.filter (fun j : Fin (m+1) ↦ b ≤ j.val)
    have hxs : x ∈ s := mem_filter.mpr ⟨mem_univ _, hx.ge⟩
    have hys : y ∈ s.erase x := mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    have he : (s.erase x).erase y = univ.filter (fun j : Fin (m+1) ↦ b+2 ≤ j.val) := by
      ext j
      simp only [s, mem_erase, mem_filter, mem_univ, true_and]
      omega
    rw [← sum_erase_add _ _ hxs, ← sum_erase_add _ _ hys, he, hs, zero_add, add_comm]
    exact adjacent_cancel p u (by omega) hx' hy' ha hp h

/-- In the single-negative-index case, a terminal run of even length and
an even number of earlier exponents of the same parity force vanishing at
the upper bound. This is the k=1 cancellation in (i) of Theorem 2.16. -/
theorem coeff_tied_zero (ha : Monotone A) (b : Fin (m+1))
    (hmax : ∀ j, A j = e ↔ b ≤ j) (hlen : (m+1 - b.val) % 2 = 0)
    (heven : prior A e b % 2 = 0) :
    (poly p u A m).coeff (e+1) = 0 := by
  have hA : ∀ j, A j ≤ e := fun j ↦
    (ha (Fin.le_last j)).trans_eq ((hmax _).mpr (Fin.le_last _))
  rw [coeff_single p u hA, sum_comm]
  apply sum_eq_zero
  intro c hc
  have he : univ.filter (fun j ↦ A j = e) = univ.filter (fun j ↦ b.val ≤ j.val) := by
    ext j
    simp [hmax]
  rw [he]
  refine cancel_suffix {p with T := 1} u (mem_domain.mp hc) ha b.val
    ((m+1 - b.val)/2) (by omega) (fun j hj ↦ (hmax j).mpr hj) ?_
  intro j hj
  rw [Fin.ext hj]
  exact heven

private theorem prior_restrict {m : ℕ} {A : Fin (m+2) → ℕ} (e : ℕ) (b : Fin (m+1)) :
    prior (fun i ↦ A i.castSucc) e b = prior A e b.castSucc := by
  unfold prior
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, (Fin.le_last b).not_gt, false_and, ite_false, add_zero]

private theorem top_last (A : Fin (m+1) → ℕ) :
    top A m = A (Fin.last m) + 1 := by
  unfold top
  rw [Fin.sum_univ_castSucc]
  simp

/-- Remove all larger exponents before cancelling. In zero-based coordinates
`b,...,t` are exactly the occurrences of e. Thus just one copy of e is in
the upper part, with any number of strictly larger exponents after it. -/
theorem coeff_tied_single {t b : ℕ} (hz : p.z ≠ 0) (ha : Monotone A)
    (ht : t ≤ m) (hb : b ≤ t) (hblock : ∀ j, A j = e ↔ b ≤ j.val ∧ j.val ≤ t)
    (hlen : (t+1-b) % 2 = 0) (heven : prior A e ⟨b, by omega⟩ % 2 = 0) :
    (poly p u A t).coeff (top A t) = 0 := by
  induction m with
  | zero =>
    omega
  | succ m ih =>
    by_cases ht' : t = m+1
    · subst t
      have hend : A (Fin.last (m+1)) = e := (hblock _).mpr ⟨hb, le_rfl⟩
      rw [top_last, hend]
      refine coeff_tied_zero p u ha ⟨b, by omega⟩ (fun j ↦ ?_) hlen heven
      rw [hblock, and_iff_left (show j.val ≤ m+1 from Fin.le_last j)]
      rfl
    have ht'' : t ≤ m := by omega
    let B := fun i : Fin (m+1) ↦ A i.castSucc
    let a := A (Fin.last (m+1))
    let w := fun i : Fin (m+1) ↦ u i.castSucc
    let v := u (Fin.last (m+1))
    let k : Fin (m+2) := ⟨t, by omega⟩
    have hk : A k = e := (hblock k).mpr ⟨hb, le_rfl⟩
    have hA : extend B a = A := by
      funext i
      cases i using Fin.lastCases <;> simp [B, a]
    have hU : extend w v = u := by
      funext i
      cases i using Fin.lastCases <;> simp [w, v]
    have hc : Cut (extend B a) t (e+1) := by
      rw [hA, ← hk]
      exact fun j ↦ ⟨fun hj ↦ Nat.succ_le_succ (ha hj.le), fun hj ↦ Nat.succ_le_succ (ha hj)⟩
    have hr : e+1 ≤ a := by
      have hl : e ≤ a := hk.symm.le.trans (ha (Fin.le_last k))
      exact lt_of_le_of_ne hl (fun he ↦ ht' (le_antisymm ht ((hblock _).mp he.symm).2))
    have htop : ∀ j, B j ≤ a := fun j ↦ ha (Fin.castSucc_lt_last j).le
    have hB : Monotone B := fun _ _ hi ↦ ha (Fin.castSucc_le_castSucc_iff.mpr hi)
    have he : prior B e ⟨b, by omega⟩ % 2 = 0 := by
      rw [prior_restrict (A := A)]
      exact heven
    have hz' := ih w hB ht'' (fun j ↦ hblock j.castSucc) he
    rw [← hA, ← hU, coeff_extend p w v hz ht htop hc hr, hz', mul_zero]

end RamifiedSiegelSeries.Insertion

module

public import RamifiedSiegelSeries.InsertionDifference
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset Polynomial
open scoped ComplexOrder

/-! The polynomial of the finite partition sum. The threshold R compares
all row bounds with one another. For sorted exponents take R equal to
one plus the first exponent after the cut. With a strict gap, R can
instead be taken equal to that exponent. -/

variable {m t R : ℕ} {A : Fin m → ℕ} {c : Config m}
variable (p : Params) (u : Fin m → ℂ)

def level (c : Config m) (t : ℕ) : ℕ := ∑ i, c.x t i

def top (A : Fin m → ℕ) (t : ℕ) : ℕ := ∑ i, if i.val < t then 0 else A i + 1

def Cut (A : Fin m → ℕ) (t R : ℕ) : Prop :=
  ∀ i, (i.val < t → A i + 1 ≤ R) ∧ (t ≤ i.val → R ≤ A i + 1)

private theorem count_below (m t : ℕ) :
    (∑ i : Fin m, if i.val < t then 1 else 0) = min m t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last]
    split <;> omega

theorem level_lower (h : Admissible A t c) : m - t ≤ level c t := by
  have hh : (∑ _ : Fin m, 1) ≤ ∑ i, (c.x t i + if c.b i < t then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    unfold Config.x
    split <;> omega
  rw [sum_add_distrib, h.tail, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hh
  unfold level
  omega

private theorem compare_rows (h : Admissible A t c) (ha : Cut A t R) (i : Fin m) :
    c.x t i + (if c.b i < t then 1 else 0) * R ≤
    (if i.val < t then 0 else A i + 1) + (if i.val < t then 1 else 0) * R := by
  have hb := h.bound i
  obtain ⟨hl, hr⟩ := ha i
  unfold Config.x at *
  split_ifs <;> simp <;> omega

theorem level_upper (h : Admissible A t c) (ha : Cut A t R) (ht : t ≤ m) :
    level c t ≤ top A t := by
  have hh := Finset.sum_le_sum (s := univ) (fun i _ ↦ compare_rows h ha i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    h.tail, count_below, min_eq_right ht] at hh
  exact Nat.le_of_add_le_add_right hh

theorem top_depth (h : Admissible A t c) (ha : Cut A t R)
    (he : level c t = top A t) (i : Fin m) (hi : t ≤ i.val) (hr : R ≤ A i) :
    c.x t i = A i + 1 := by
  have ht : t ≤ m := by omega
  have hh := (sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ compare_rows h ha j)).mp (by
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
      h.tail, count_below, min_eq_right ht]
    exact congrArg (· + t * R) he) i (mem_univ i)
  simp only [hi.not_gt, ite_false, zero_mul, add_zero] at hh
  unfold Config.x at *
  split at hh <;> simp at hh <;> omega

def poly (A : Fin m → ℕ) (t : ℕ) : ℂ[X] :=
  ∑ c ∈ domain A t, C (weight { p with T := 1 } A u c t) * X ^ level c t

theorem poly_eval (A : Fin m → ℕ) (t : ℕ) :
    (poly p u A t).eval p.T = series p A u t := by
  rw [poly, eval_finsetSum, series]
  apply sum_congr rfl
  intro c _
  rw [eval_mul, eval_C, eval_pow, eval_X, level, ← prod_pow_eq_pow_sum, weight, weight,
    mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  change ((p.pi * 1 * p.q) ^ c.x t i * point p A u c t i *
    (∏ j, pair p c t i j * rho p A c t i j)) * p.T ^ c.x t i = _
  rw [row, mul_one, mul_pow (p.pi * p.T), mul_pow p.pi, mul_pow p.pi]
  ring

theorem poly_low (A : Fin m → ℕ) (t : ℕ) : X ^ (m-t) ∣ poly p u A t :=
  Finset.dvd_sum (fun _ hc ↦ dvd_mul_of_dvd_right
    (pow_dvd_pow X (level_lower (mem_domain.mp hc))) _)

theorem poly_bound (ha : Cut A t R) (ht : t ≤ m) :
    (poly p u A t).natDegree ≤ top A t :=
  natDegree_sum_le_of_forall_le _ _ fun _ hc ↦ (natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow_le _).trans (level_upper (mem_domain.mp hc) ha ht))

private theorem all_tail (hc : Admissible A m c) (i : Fin m) : c.x m i = 0 := by
  have he : (∑ j, if c.b j < m then 1 else 0) = ∑ _ : Fin m, 1 := by
    rw [hc.tail]
    simp
  have hi := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset (Fin m))) ↦
    show (if c.b j < m then 1 else 0) ≤ 1 by split <;> omega)).mp he i (mem_univ _)
  unfold Config.x
  split at hi <;> omega

private theorem tail_pos (hq : 1 < p.q) (c : Config m) :
    0 < tailWeight p c m := by
  have hq0 := zero_lt_one.trans hq
  apply mul_pos (pow_pos hq0 _)
  apply prod_pos
  intro l _
  unfold tailFactor
  split
  · rename_i he
    obtain ⟨i, hi⟩ := he
    have hs : 0 < (∑ j, if c.b j ≤ l then 1 else 0) :=
      sum_pos' (fun j _ ↦ Nat.zero_le _) ⟨i, mem_univ _, by simp [hi]⟩
    apply inv_pos.mpr
    apply sub_pos.mpr
    apply one_lt_pow₀ hq
    generalize (∑ j, if c.b j ≤ l then 1 else 0) = n at *
    have : 1 * 2 ≤ n * (n+1) := Nat.mul_le_mul hs (by omega)
    unfold Q
    omega
  · exact one_pos

private theorem weight_pos (hq : 1 < p.q) (hc : Admissible A m c) :
    0 < weight p A u c m := by
  have hq0 := zero_lt_one.trans hq
  have hqi := inv_pos.mpr hq0
  have hqi' := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  apply mul_pos (tail_pos p hq c)
  apply prod_pos
  intro i _
  unfold row
  rw [all_tail hc, pow_zero, one_mul]
  apply mul_pos
  · simp only [point, all_tail hc, ite_true, mul_one]
    split_ifs <;> first | exact hqi' | exact mul_pos hqi' hqi | exact one_pos
  · apply prod_pos
    intro j _
    have hr : rho p A c m i j = 1 := by simp [rho, all_tail hc]
    rw [hr, mul_one]
    simp only [pair, all_tail hc, Nat.zero_sub, max_self, pow_zero, one_mul]
    split_ifs <;> (try simp only [mul_one, one_mul]) <;> first | exact mul_pos hqi hqi | exact hqi | exact one_pos

theorem coeff_tail_pos (A : Fin m → ℕ) (hq : 1 < p.q) :
    0 < (poly p u A m).coeff (top A m) := by
  rw [poly, finsetSum_coeff]
  apply sum_pos
  · intro c hc
    have he : top A m = level c m := by
      simp [top, level, all_tail (mem_domain.mp hc)]
    rw [coeff_C_mul_X_pow, ite_eq_left he]
    exact weight_pos {p with T := 1} u hq (mem_domain.mp hc)
  · refine ⟨⟨id, fun _ ↦ 0⟩, mem_domain.mpr ?_⟩
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
    · by_cases hm : m = 0
      · simp [hm]
      · simp [Nat.pos_of_ne_zero hm]
    · simp
    · intro i
      have := i.isLt
      simp only [Config.x]
      omega
    · simp


/-- Above a strict cut, the top coefficient changes by one explicit boundary factor. -/
theorem coeff_extend {a : ℕ} (v : ℂ) (hz : p.z ≠ 0) (ht : t ≤ m)
    (hA : ∀ i, A i ≤ a) (ha : Cut (extend A a) t R) (hr : R ≤ a) :
    (poly p (extend u v) (extend A a) t).coeff (top (extend A a) t) =
      P {p with T := 1} A u (a+1) * V p (r A (a+1)) v * (poly p u A t).coeff (top A t) := by
  have hmax : ∀ i, extend A a i ≤ a := by
    intro i
    cases i using Fin.lastCases <;> simp [hA]
  have hd : top (extend A a) t = top A t + (a+1) := by
    unfold top
    rw [Fin.sum_univ_castSucc]
    simp [ht.not_gt]
  rw [poly, finsetSum_coeff, poly, finsetSum_coeff, mul_sum]
  refine (sum_subset (filter_subset _ _ : fibre A t a a ⊆ domain (extend A a) t) ?_).symm.trans ?_
  · intro C hc hn
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro he
    have hx := top_depth (mem_domain.mp hc) ha he.symm (Fin.last m) ht
      (by simpa using hr)
    rw [extend_last] at hx
    exact hn (mem_filter.mpr ⟨hc, (at_maximum (mem_domain.mp hc) hmax _ hx).2, hx⟩)
  symm
  apply sum_bij (fun c _ ↦ ins c t a)
  · intro c hc
    simp [admissible_ins le_rfl, mem_domain.mp hc]
  · exact fun _ _ _ _ he ↦ ins_injective t a he
  · intro C hC
    simp only [mem_filter, mem_domain] at hC
    obtain ⟨c, hc, he⟩ := delete_last hC.1 hC.2.1 hC.2.2
    exact ⟨c, mem_domain.mpr hc, he⟩
  · intro c hc
    have hl : level (ins c t a) t = level c t + (a+1) := by
      simp [level, Fin.sum_univ_castSucc]
    rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow, hd, hl,
      weight_ins {p with T := 1} u v hz (mem_domain.mp hc)
        (fun i ↦ (hA i).trans (Nat.le_succ _)) le_rfl]
    simp only [Nat.not_succ_le_self, ite_false, Nat.add_right_cancel_iff]
    split <;> simp [V, L, Params.q]

/-- Nonvanishing of the factors used in the degree argument. -/
structure Regular (p : Params) : Prop where
  q_gt : 1 < p.q
  pi_ne : p.pi ≠ 0
  g_ne : p.g ≠ 0

theorem Regular.z_ne {p : Params} (h : Regular p) : p.z ≠ 0 := by
  have hq : p.q ≠ 0 := (zero_lt_one.trans h.q_gt).ne'
  intro hz
  exact hq (by simp [Params.q, hz])

private theorem boundary_ne (hp : Regular p) (hu : ∀ i, u i ≠ 0) {v : ℂ} (hv : v ≠ 0)
    (A : Fin m → ℕ) (h : ℕ) :
    P {p with T := 1} A u h * V p (r A h) v ≠ 0 := by
  apply mul_ne_zero
  · simp only [P, mul_one]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.pi_ne) (pow_ne_zero _ hp.z_ne))
      (prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    split
    · exact mul_ne_zero hp.g_ne (hu i)
    · exact one_ne_zero
  · unfold V
    split
    · exact neg_ne_zero.mpr (inv_ne_zero (zero_lt_one.trans hp.q_gt).ne')
    · exact mul_ne_zero (mul_ne_zero (inv_ne_zero hp.z_ne) hp.g_ne) hv

theorem coeff_ne (hp : Regular p) (hu : ∀ i, u i ≠ 0)
    (ht : t ≤ m) (ha : Monotone A) (hc : Cut A t R)
    (hr : ∀ i, t ≤ i.val → R ≤ A i) :
    (poly p u A t).coeff (top A t) ≠ 0 := by
  induction m with
  | zero =>
    have : t = 0 := by omega
    subst t
    exact (coeff_tail_pos p u A hp.q_gt).ne'
  | succ m ih =>
    by_cases h : t = m+1
    · subst t
      exact (coeff_tail_pos p u A hp.q_gt).ne'
    have ht' : t ≤ m := by omega
    let B := fun i : Fin m ↦ A i.castSucc
    let b := A (Fin.last m)
    let w := fun i : Fin m ↦ u i.castSucc
    let v := u (Fin.last m)
    have hA : extend B b = A := by
      funext i
      cases i using Fin.lastCases <;> simp [B, b]
    have hU : extend w v = u := by
      funext i
      cases i using Fin.lastCases <;> simp [w, v]
    have hw : ∀ i, w i ≠ 0 := fun i ↦ hu i.castSucc
    have hB : Monotone B := fun _ _ hi ↦ ha (Fin.castSucc_le_castSucc_iff.mpr hi)
    have htop : ∀ i, B i ≤ b := fun i ↦ ha (Fin.castSucc_lt_last i).le
    have hnew : Cut (extend B b) t R := by rw [hA]; exact hc
    rw [← hA, ← hU, coeff_extend p w v hp.z_ne ht' htop hnew (hr _ ht')]
    exact mul_ne_zero (boundary_ne p w hp hw (hu _) _ _)
      (ih w hw ht' hB (fun i ↦ hc i.castSucc) (fun i ↦ hr i.castSucc))

/-- Sharpness for t=0 or a strict gap between positions t and t+1
(one-based indexing), with any number of ties on either side. -/
theorem degree_eq (hp : Regular p) (hu : ∀ i, u i ≠ 0)
    (ht : t < m) (ha : Monotone A)
    (gap : ∀ i, i.val < t → A i < A ⟨t,ht⟩) :
    (poly p u A t).natDegree = top A t := by
  have hr : ∀ i, t ≤ i.val → A ⟨t,ht⟩ ≤ A i := fun i hi ↦ ha hi
  have hc : Cut A t (A ⟨t,ht⟩) := fun i ↦
    ⟨gap i, fun hi ↦ (hr i hi).trans (Nat.le_succ _)⟩
  exact natDegree_eq_of_le_of_coeff_ne_zero (poly_bound p u hc ht.le)
    (coeff_ne p u hp hu ht.le ha hc hr)


theorem poly_bound_sorted (ht : t < m) (ha : Monotone A) :
    (poly p u A t).natDegree ≤ top A t := by
  refine poly_bound p u (R := A ⟨t,ht⟩ + 1) (fun i ↦ ⟨?_, ?_⟩) ht.le
  · exact fun hi ↦ Nat.succ_le_succ (ha hi.le)
  · exact fun hi ↦ Nat.succ_le_succ (ha hi)

end RamifiedSiegelSeries.Insertion

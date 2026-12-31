module

public import RamifiedSiegelSeries.InsertionWeights
public import Mathlib.Data.Fintype.Powerset

/-!
# Cancellation of the subset sum in a nonnegative block

A position outside the chosen block contributes one more than its
zero-based index to the total exponent. Splitting the resulting weighted
sum at the two ends avoids division by Gaussian binomial denominators.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.TailGaussian
open Finset
open scoped Classical

variable {n : ℕ}

private theorem split (e : Fin n ↪ Fin (n+1)) (a : Fin (n+1)) (ha : ∀ i, e i ≠ a)
    (hb : ∀ j, j ≠ a → ∃ i, e i = j) (f : Finset (Fin (n+1)) → ℂ) :
    (∑ S, f S) = (∑ S : Finset (Fin n), f (S.map e)) +
      ∑ S : Finset (Fin n), f (insert a (S.map e)) := by
  let d (S : Finset (Fin (n+1))) := univ.filter fun i => e i ∈ S
  have hd (S : Finset (Fin (n+1))) (j : Fin (n+1)) :
      j ∈ (d S).map e ↔ j ≠ a ∧ j ∈ S := by
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact ⟨ha i,(mem_filter.mp hi).2⟩
    · rintro ⟨hne,h⟩
      obtain ⟨i,rfl⟩ := hb j hne
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have h0 (S : Finset (Fin n)) : a ∉ S.map e := by simp [ha]
  rw [← sum_filter_add_sum_filter_not _ (fun S => a ∉ S)]
  congr 1
  · symm
    apply sum_bij (fun S _ => S.map e)
    · intro S hS; simp [h0]
    · intro S _ T _ h; exact map_injective e h
    · intro S hS
      refine ⟨d S,mem_univ _,?_⟩
      have h := (mem_filter.mp hS).2
      ext j; rw [hd]; grind
    · intros; rfl
  · symm
    apply sum_bij (fun S _ => insert a (S.map e))
    · intro S hS; simp
    · intro S _ T _ h
      ext i
      have he := Finset.ext_iff.mp h (e i)
      simpa [ha i] using he
    · intro S hS
      refine ⟨d S,mem_univ _,?_⟩
      have h := (mem_filter.mp hS).2
      ext j; rw [mem_insert, hd]; grind
    · intros; rfl

def cross (r : ℂ) (S : Finset (Fin n)) :=
  ∏ i : Fin n, ∏ j : Fin n, if j < i ∧ j ∈ S ∧ i ∉ S then r else 1

def w (r : ℂ) (S : Finset (Fin n)) :=
  ∏ i : Fin n, if i ∈ S then 1 else r^(i.val+1)

variable (r : ℂ)

private theorem last_notin (S : Finset (Fin n)) :
    Fin.last n ∉ S.map Fin.castSuccEmb := by
  rintro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact (Fin.castSucc_lt_last i).ne hi

private theorem mem_cast (S : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ S.map Fin.castSuccEmb ↔ i ∈ S :=
  mem_map' _

private theorem cross_last (S : Finset (Fin n)) :
    cross r (S.map Fin.castSuccEmb) = cross r S * r^S.card := by
  rw [cross,Fin.prod_univ_castSucc]
  simp_rw [Fin.prod_univ_castSucc]
  simp only [mem_cast, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last,
    (Fin.castSucc_lt_last _).not_gt, last_notin, lt_self_iff_false, not_false_eq_true,
    true_and, and_true, false_and, ite_false, mul_one]
  rw [← prod_filter]
  simp [cross]

private theorem cross_insert (S : Finset (Fin n)) :
    cross r (insert (Fin.last n) (S.map Fin.castSuccEmb)) = cross r S := by
  rw [cross, Fin.prod_univ_castSucc]
  simp_rw [Fin.prod_univ_castSucc]
  simp [cross, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).not_gt]

private theorem w_last (S : Finset (Fin n)) :
    w r (S.map Fin.castSuccEmb) = w r S * r^(n+1) := by
  rw [w, Fin.prod_univ_castSucc]
  simp [w]

private theorem w_insert (S : Finset (Fin n)) :
    w r (insert (Fin.last n) (S.map Fin.castSuccEmb)) = w r S := by
  rw [w, Fin.prod_univ_castSucc]
  simp [w, (Fin.castSucc_lt_last _).ne]

private theorem last_surj (j : Fin (n+1)) (h : j ≠ Fin.last n) :
    ∃ i : Fin n, Fin.castSuccEmb i = j := by
  cases j using Fin.lastCases with
  | last => contradiction
  | cast i => exact ⟨i,rfl⟩

private theorem q_step (k : ℕ) : Q (k+1) = Q k + (k+1) := by
  unfold Q
  rw [show (k+1)*(k+1+1) = k*(k+1) + (k+1)*2 by ring]
  omega

theorem cross_weight (S : Finset (Fin n)) : cross r S * r ^ Q (n-S.card) = w r S := by
  induction n with
  | zero =>
    have h : S = ∅ := by ext i; exact Fin.elim0 i
    simp [h,cross,w,Q]
  | succ n ih =>
    let T := univ.filter fun i : Fin n => i.castSucc ∈ S
    have ht (i : Fin n) : i ∈ T ↔ i.castSucc ∈ S := by simp [T]
    by_cases h : Fin.last n ∈ S
    · have he : S = insert (Fin.last n) (T.map Fin.castSuccEmb) := by
        ext j
        cases j using Fin.lastCases with
        | last => simp [h]
        | cast i => simp [(Fin.castSucc_lt_last i).ne, ht]
      rw [he,cross_insert, w_insert,card_insert_of_notMem (last_notin _),card_map,
        Nat.add_sub_add_right,ih]
    · have he : S = T.map Fin.castSuccEmb := by
        ext j
        cases j using Fin.lastCases with
        | last => simp [h]
        | cast i => simp [ht]
      have hh : T.card ≤ n := by simpa using Finset.card_le_univ T
      rw [he,cross_last,w_last,card_map,← ih,mul_assoc,mul_assoc,← pow_add,← pow_add,
        show n+1-T.card = n-T.card+1 by omega,q_step,
        show T.card+(Q (n-T.card)+(n-T.card+1)) = Q (n-T.card)+(n+1) by omega]


private theorem first_surj (j : Fin (n+1)) (h : j ≠ 0) :
    ∃ i : Fin n, Fin.succEmb n i = j := by
  cases j using Fin.cases with
  | zero => contradiction
  | succ i => exact ⟨i,rfl⟩

private theorem first_notin (S : Finset (Fin n)) : 0 ∉ S.map (Fin.succEmb n) := by
  rintro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact (Fin.succ_ne_zero i) hi

private theorem mem_succ (S : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ S.map (Fin.succEmb n) ↔ i ∈ S :=
  mem_map' _

private theorem w_shift (S : Finset (Fin n)) :
    (∏ i : Fin n, if i ∈ S then 1 else r^(i.val+1+1)) * r^S.card = r^n * w r S := by
  have hc : (∏ i, if i ∈ S then r else 1) = r^S.card := by
    rw [← prod_filter]
    simp
  rw [← hc, ← prod_mul_distrib, show r^n = ∏ _i : Fin n, r by simp, w,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp [pow_succ, mul_comm]

private theorem w_first (S : Finset (Fin n)) :
    w r (S.map (Fin.succEmb n)) * r^S.card = r^(n+1) * w r S := by
  rw [w,Fin.prod_univ_succ]
  simp only [first_notin,ite_false,Fin.val_zero,zero_add,pow_one,mem_succ,Fin.val_succ]
  rw [mul_assoc,w_shift,pow_succ',mul_assoc]

private theorem w_first_insert (S : Finset (Fin n)) :
    w r (insert 0 (S.map (Fin.succEmb n))) * r^(S.card+1) = r^(n+1) * w r S := by
  rw [w,Fin.prod_univ_succ]
  simp only [mem_insert,Fin.succ_ne_zero, false_or, true_or,ite_true,mem_succ,
    Fin.val_succ, one_mul]
  rw [pow_succ, ← mul_assoc, w_shift,pow_succ, mul_right_comm]

def total (n : ℕ) (f : ℕ → ℂ) := ∑ S : Finset (Fin n), w r S * f S.card

private theorem total_zero (f : ℕ → ℂ) : total r 0 f = f 0 := by
  have he : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S
    have h : S = ∅ := by ext i; exact Fin.elim0 i
    exact iff_of_true (mem_univ _) (mem_singleton.mpr h)
  rw [total,he,sum_singleton]
  simp [w]

theorem total_last (n : ℕ) (f : ℕ → ℂ) :
    total r (n+1) f = r^(n+1) * total r n f + total r n (fun k => f (k+1)) := by
  rw [total, split Fin.castSuccEmb (Fin.last n) (fun i => (Fin.castSucc_lt_last i).ne) last_surj]
  simp only [w_last,w_insert,card_map,card_insert_of_notMem (last_notin _),total,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem total_first (n : ℕ) (f : ℕ → ℂ) :
    total r (n+1) (fun k => r^k * f k) =
      r^(n+1) * (total r n f + total r n (fun k => f (k+1))) := by
  rw [total, split (Fin.succEmb n) 0 Fin.succ_ne_zero first_surj]
  simp only [card_map,card_insert_of_notMem (first_notin _),← mul_assoc, w_first,
    w_first_insert, total, mul_add, mul_sum]

theorem total_normalized (f : ℕ → ℂ) (h0 : f 0 = 1) (h1 : f 1 = 1-r)
    (h : ∀ k, f (k+2) = (1-r) * f (k+1) + r*(1-r^(k+1))* f k) (n : ℕ) :
    total r n f = 1 ∧ total r n (fun k => f (k+1)) = 1-r^(n+1) ∧
      total r n (fun k => r^k * f k) = r^n*(2-r^n) := by
  induction n with
  | zero =>
    rw [total_zero,total_zero,total_zero,h0,h1]
    simp
    ring
  | succ n ih =>
    have he : total r n (fun k => f (k+2)) =
        (1-r)*total r n (fun k => f (k+1)) + r*total r n f -
          r^2 * total r n (fun k => r^k * f k) := by
      simp only [total, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun S _ => ?_
      rw [h S.card,pow_succ r S.card]
      ring
    rw [total_last,total_last,total_first]
    change _ ∧ _ + total r n (fun k => f (k+2)) = _ ∧ _
    rw [he,ih.1,ih.2.1,ih.2.2]
    simp only [pow_succ]
    constructor
    · ring
    constructor <;> ring

theorem total_nonempty (f : ℕ → ℂ) (h0 : f 0 = 1) (h1 : f 1 = 1-r)
    (h : ∀ k, f (k+2) = (1-r) * f (k+1) + r*(1-r^(k+1))* f k) (n : ℕ) :
    (∑ S : Finset (Fin n) with S.Nonempty,
      cross r S * r^Q (n-S.card) * f S.card) = 1-r^Q n := by
  have he := (total_normalized r f h0 h1 h n).1
  rw [total,← sum_filter_add_sum_filter_not _ Finset.Nonempty] at he
  have hem : (univ.filter fun S : Finset (Fin n) => ¬ S.Nonempty) = {∅} := by
    ext S; simp
  rw [hem,sum_singleton, ← cross_weight,card_empty,h0,Nat.sub_zero,mul_one,
    show cross r (∅ : Finset (Fin n)) = 1 by simp [cross],one_mul] at he
  simp_rw [cross_weight]
  exact eq_sub_of_add_eq he

end RamifiedSiegelSeries.Insertion.TailGaussian

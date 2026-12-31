module

public import RamifiedSiegelSeries.SwapPoint

/-! # The two distinguished columns in the exponent ρ -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Finset Kind

variable {n : ℕ} (w : Window n) (p : Params) {t : ℕ} {c : Config n} {i j : Fin n}

def core (c : Config n) (t : ℕ) (i : Fin n) :=
  (if w.out i ∧ w.out (c.s i) then rho p w.A c t i w.a * rho p w.A c t i w.b else 1) *
    ∏ j ∈ w.extSet, rho p w.A c t i j

def columns (c : Config n) (t : ℕ) := ∏ i, w.core p c t i

private theorem direction (ho : w.out i) (j : Fin n) : w.τ j < i ↔ j < i := by
  simpa only [w.τo ho] using w.ltτ j ho

theorem columns_conj (c : Config n) (t : ℕ) :
    w.columns p (w.conj c) t = w.columns p c t := by
  unfold columns
  rw [← Equiv.prod_comp w.τ (w.core p (w.conj c) t)]
  apply prod_congr rfl
  intro i _
  have ho (j : Fin n) : w.out (w.τ j) ↔ w.out j := by
    rcases w.tri j with rfl|rfl|hj
    · simp [out]
    · simp [out]
    · rw [w.τo hj]
  simp only [core,cs,ho]
  congr 1
  · split
    next h => simp only [rho,cx,cs]; rw [w.τo h.1,w.τo h.2]
    · rfl
  · apply prod_congr rfl
    intro j hj
    have h := w.ext_mem.mp hj
    have he : w.τ i = j ↔ i = j := by
      conv => lhs; rhs; rw [← w.τo h]
      exact w.τ.injective.eq_iff
    simp only [rho,cx,cs,w.direction h,he,w.τ.injective.eq_iff]

theorem columns_flip (c : Config n) (t : ℕ) :
    w.columns p (w.flip c) t = w.columns p c t := by
  apply prod_congr rfl
  intro i _
  by_cases ho : w.out i
  · simp [core,rho,w.fo c ho]
  have he : i = w.a ∨ i = w.b := by have := w.tri i; tauto
  simp only [core,ho,false_and,ite_false,one_mul]
  apply prod_congr rfl
  intro j hj
  have hj' := w.ext_mem.mp hj
  have hn : i ≠ j := by rcases he with rfl|rfl; exact hj'.1.symm; exact hj'.2.symm
  have hflip : (w.flip c).s i = w.τ (c.s i) := by rcases he with rfl|rfl <;> simp
  simp only [rho,hn,false_and,ite_false,fx,hflip,w.direction hj']

def R (k : Kind) : ℂ := match k with
  | peak => p.q⁻¹
  | stay | go => p.z⁻¹
  | _ => 1

def S (k : Kind) : ℂ := if k = go then p.z⁻¹ else 1

def extra (f : Kind → ℂ) (d : Bool) (c : Config n) (t : ℕ) (i : Fin n) :=
  if d ∧ i = w.b then f (w.kind c t i) else 1

theorem liftH (d : Bool) (h : Admissible (w.D d) t c) : Admissible w.H t c := by
  have he (i : Fin n) : w.D d i ≤ w.H i := by
    rcases w.tri i with rfl|rfl|hi
    · rw [Da,Ha]; split <;> omega
    · rw [Db,Hb]; split <;> omega
    · rw [w.Do d hi,w.Ho hi]
  exact ⟨h.invol,h.stable,h.tail,h.packed,fun i ↦
    (h.bound i).trans (Nat.succ_le_succ (he i)),fun i k ↦ (h.strict i k).trans (he i)⟩

private theorem same (d : Bool) (hi : w.out i) (hs : w.out (c.s i)) :
    rho p (w.D d) c t i w.a * rho p (w.D d) c t i w.b =
    rho p w.A c t i w.a * rho p w.A c t i w.b := by
  have ha : i < w.b ↔ i < w.a := by have := w.sides hi; have := w.lt; omega
  have hb : c.s i < w.b ↔ c.s i < w.a := by have := w.sides hs; have := w.lt; omega
  cases d
  · rfl
  · simp [rho,hi.1,hi.2,w.ha,w.hb,ha,hb,mul_comm]

private theorem fixed_col (d : Bool) (h : Admissible (w.D d) t c)
    (hi : ¬ w.out i) (hs : c.s i = i) :
    rho p (w.D d) c t i w.a * rho p (w.D d) c t i w.b =
      w.extra (R p) d c t i * w.extra (S p) d c t (c.s i) := by
  have hx := h.bound i
  have he : i = w.a ∨ i = w.b := by have := w.tri i; tauto
  rcases he with rfl|rfl
  · have hh : c.x t w.a - (w.D d w.b + 1 + 1) = 0 := by
      rw [Da] at hx; rw [Db]; split <;> split at hx <;> omega
    simp [rho,hs,w.ne,w.lt,hh,extra,-Db]
  · cases d
    · have hh : c.x t w.b - (w.e+1) = 0 := by simp at hx; omega
      simp [rho,hs,w.ne.symm,w.lt.not_gt,hh,extra]
    · simp at hx
      simp [rho,hs,w.ne.symm,w.lt.not_gt,extra,kind]
      rcases lt_trichotomy (c.x t w.b) (w.e+1) with hl|hl|hl
      · simp [show c.x t w.b ≤ w.e by omega, R,S,Nat.sub_eq_zero_of_le (show c.x t w.b ≤ w.e by omega)]
      · simp [hl,R,S]
      · simp [show c.x t w.b = w.e+2 by omega,R,S,Params.q]

private theorem mobile_col (d : Bool) (h : Admissible (w.D d) t c)
    (hi : ¬ (w.out i ∧ w.out (c.s i))) (hs : c.s i ≠ i) :
    rho p (w.D d) c t i w.a * rho p (w.D d) c t i w.b =
      w.extra (R p) d c t i * w.extra (S p) d c t (c.s i) := by
  have H := w.liftH d h
  have hx : c.x t i ≤ w.e+1 := by
    have := w.xle H i
    by_contra! he
    exact hs (at_maximum H w.Hm i (by omega)).2
  have hst := w.st H i
  have hsi := h.invol i
  have hg : i < c.s i → c.x t i ≤ w.D d i := h.strict i
  have hl : c.s i < i → c.x t i ≤ w.D d (c.s i) := by
    intro hli
    rw [← hst]
    exact h.strict _ (by rwa [hsi])
  have hb : c.x t i - (w.D d w.b + (if i < w.b then 1 else 0) +
      (if c.s i < w.b then 1 else 0)) = 0 := by
    have ha := w.adj
    unfold out at hi
    have hd : w.e ≤ w.D d w.b := by rw [Db]; split <;> omega
    by_cases hi' : i = w.b
    · rw [show w.D d i = w.D d w.b from congrArg _ hi'] at hg
      split_ifs <;> omega
    by_cases hj' : c.s i = w.b
    · rw [show w.D d (c.s i) = w.D d w.b from congrArg _ hj'] at hl
      split_ifs <;> omega
    rw [Db]
    split_ifs <;> omega
  simp only [rho,hs,and_false,ite_false,hb,pow_zero,mul_one]
  by_cases hc : c.x t i ≤ w.e
  · have ha : c.x t i - (w.D d w.a + (if i < w.a then 1 else 0) +
        (if c.s i < w.a then 1 else 0)) = 0 := by rw [Da]; split_ifs <;> omega
    simp only [ha,pow_zero,extra,kind,hst,hc,ite_true]
    simp [R,S]
  have he : c.x t i = w.e+1 := by omega
  cases d
  · simp [extra,he]; rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  · simp only [extra,kind,hst,he,Da,hs,hsi]
    have ha := w.adj
    have h1 : i = w.a → c.s i < w.a := by
      rintro rfl
      simp at hg
      omega
    have h2 : c.s i = w.a → i < w.a := by
      intro he'
      rw [he',Da] at hl
      simp at hl
      omega
    unfold out at hi
    simp [S,R]
    split_ifs <;> first | contradiction | omega | simp

theorem rho_row (d : Bool) (h : Admissible (w.D d) t c) (i : Fin n) :
    ∏ j, rho p (w.D d) c t i j = w.core p c t i *
      (w.extra (R p) d c t i * w.extra (S p) d c t (c.s i)) := by
  have he : (∏ j ∈ w.extSet, rho p (w.D d) c t i j) = ∏ j ∈ w.extSet, rho p w.A c t i j := by
    apply prod_congr rfl
    intro j hj
    simp only [rho,w.Do d (w.ext_mem.mp hj)]
  rw [w.prod2,he,core]
  split
  next ho => simp [w.same p d ho.1 ho.2,extra,ho.1.2,ho.2.2]
  next ho =>
    by_cases hs : c.s i = i
    · rw [w.fixed_col p d h (by simpa [hs] using ho) hs]; ring
    · rw [w.mobile_col p d h ho hs]; ring

theorem extra_prod (f : Kind → ℂ) (d : Bool) (c : Config n) (t : ℕ) :
    (∏ i, w.extra f d c t i) = if d then f (w.kind c t w.b) else 1 := by
  rw [prod_eq_single w.b]
  · simp [extra]
  · intro i _ hi; simp [extra,hi]
  · simp

theorem rho_prod (d : Bool) (h : Admissible (w.D d) t c) :
    (∏ i, ∏ j, rho p (w.D d) c t i j) = w.columns p c t *
      (if d then R p (w.kind c t w.b) * S p (w.kind c t w.b) else 1) := by
  have he : (∏ i, w.extra (S p) d c t (c.s i)) = ∏ i, w.extra (S p) d c t i :=
    Equiv.prod_comp h.invol.toPerm _
  simp_rw [w.rho_row p d h,prod_mul_distrib]
  rw [he,w.extra_prod,w.extra_prod,columns]
  cases d <;> simp

end RamifiedSiegelSeries.Insertion.Swap.Window

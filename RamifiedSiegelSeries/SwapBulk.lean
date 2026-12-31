module

public import RamifiedSiegelSeries.SwapRho
public import RamifiedSiegelSeries.SwapPointProduct

/-! # A common domain and the local coefficients of the two sums -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Finset Kind

variable {n : ℕ} (w : Window n) (p : Params) {t : ℕ} {c : Config n} {i j : Fin n}

def legal (k : Kind) : Bool := k != go && k != peak

theorem allowed (d : Bool) (h : Admissible w.H t c) :
    Admissible (w.D d) t c ↔ legal (w.kind c t (if d then w.a else w.b)) = true := by
  let l := if d then w.a else w.b
  have hl : w.D d l = w.e := by cases d <;> simp [l]
  have hi (i : Fin n) (hi : i ≠ l) : w.D d i = w.H i := by
    rcases w.tri i with rfl|rfl|ho
    · cases d <;> simp [l] at hi ⊢
    · cases d <;> simp [l] at hi ⊢
    · rw [w.Do d ho,w.Ho ho]
  trans c.x t l ≤ w.e+1 ∧ (l < c.s l → c.x t l ≤ w.e)
  · constructor
    · intro hd
      rw [← hl]
      exact ⟨hd.bound l, hd.strict l⟩
    · rintro ⟨hb,hs⟩
      refine ⟨h.invol,h.stable,h.tail,h.packed,?_,?_⟩
      · intro i
        by_cases he : i = l
        · rw [he,hl]; exact hb
        · rw [hi i he]; exact h.bound i
      · intro i
        by_cases he : i = l
        · rw [he,hl]; exact hs
        · rw [hi i he]; exact h.strict i
  · change _ ↔ legal (w.kind c t l) = true
    unfold kind
    split_ifs <;> simp [legal] <;> omega

def bulk (c : Config n) (t : ℕ) :=
  w.points p c t * (∏ i, ∏ j, pair p c t i j) * w.columns p c t

def scalar (d : Bool) (x y : Kind) : ℂ :=
  if legal (if d then x else y) then
    (if x = stay then w.top p d w.a else 1) *
    (if y = stay then w.top p d w.b else 1) *
    (if d then R p y * S p y else 1)
  else 0

def term (d : Bool) (c : Config n) (t : ℕ) :=
  w.bulk p c t * w.scalar p d (w.kind c t w.a) (w.kind c t w.b)

theorem factor (d : Bool) (h : Admissible (w.D d) t c) :
    w.term p d c t = weight p (w.D d) (w.v d) c t := by
  have hl := (w.allowed d (w.liftH d h)).mp h
  rw [apply_ite (w.kind c t)] at hl
  have hc : ∏ i, w.coeff p d c t i =
      (if w.kind c t w.a = stay then w.top p d w.a else 1) *
      (if w.kind c t w.b = stay then w.top p d w.b else 1) := by
    have hh : ∏ i ∈ w.extSet, w.coeff p d c t i = 1 := by
      apply prod_eq_one
      exact fun i hi ↦ by simp [coeff,w.ext_mem.mp hi]
    rw [w.prod2,hh]
    simp [coeff,out]
  have hp : ∏ i, point p (w.D d) (w.v d) c t i =
      (∏ i, w.basePoint p c t i) * ∏ i, w.coeff p d c t i := by
    simp_rw [w.point_eq p d h,prod_mul_distrib]
  unfold term bulk points scalar weight row
  simp only [prod_mul_distrib,hp,w.rho_prod p d h,hc,hl,ite_true]
  ring

theorem series_eq (d : Bool) (t : ℕ) :
    series p (w.D d) (w.v d) t = ∑ c ∈ domain w.H t, w.term p d c t := by
  unfold series
  trans ∑ c ∈ domain (w.D d) t, w.term p d c t
  · exact sum_congr rfl fun _ h ↦ (w.factor p d (mem_domain.mp h)).symm
  apply sum_subset (fun _ h ↦ mem_domain.mpr (w.liftH d (mem_domain.mp h)))
  intro c h hn
  rw [mem_domain,w.allowed d (mem_domain.mp h),apply_ite (w.kind c t)] at hn
  simp [term,scalar,hn]

end RamifiedSiegelSeries.Insertion.Swap.Window

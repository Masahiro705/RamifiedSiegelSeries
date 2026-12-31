module

public import RamifiedSiegelSeries.SwapWindow

/-! # Fixed points in the two orders -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Finset Kind

variable {n : ℕ} (w : Window n) (p : Params) {t : ℕ} {c : Config n} {i j : Fin n}

def D (d : Bool) := if d then w.A ∘ w.τ else w.A
def v (d : Bool) := if d then w.u ∘ w.τ else w.u
@[simp] theorem Da (d : Bool) : w.D d w.a = if d then w.e else w.e+1 := by
  cases d <;> simp [D, w.ha,w.hb]
@[simp] theorem Db (d : Bool) : w.D d w.b = if d then w.e+1 else w.e := by
  cases d <;> simp [D, w.ha,w.hb]
@[simp] theorem va (d : Bool) : w.v d w.a = if d then w.u w.b else w.u w.a := by
  cases d <;> simp [v]
@[simp] theorem vb (d : Bool) : w.v d w.b = if d then w.u w.a else w.u w.b := by
  cases d <;> simp [v]
theorem Do (d : Bool) (hi : w.out i) : w.D d i = w.A i := by cases d <;> simp [D,w.τo hi]
theorem vo (d : Bool) (hi : w.out i) : w.v d i = w.u i := by cases d <;> simp [v,w.τo hi]

def extSet := univ.filter w.out
@[simp] theorem ext_mem : i ∈ w.extSet ↔ w.out i := by simp [extSet]
theorem prod2 (f : Fin n → ℂ) :
    ∏ i, f i = f w.a * f w.b * ∏ i ∈ w.extSet, f i := by
  have he : (univ : Finset (Fin n)) = insert w.a (insert w.b w.extSet) := by
    ext; simp [out]; tauto
  rw [he,prod_insert,prod_insert,mul_assoc] <;> simp [out,w.ne]
theorem sum2 (f : Fin n → ℕ) :
    ∑ i, f i = f w.a + f w.b + ∑ i ∈ w.extSet, f i := by
  have he : (univ : Finset (Fin n)) = insert w.a (insert w.b w.extSet) := by
    ext; simp [out]; tauto
  rw [he,sum_insert,sum_insert,add_assoc] <;> simp [out,w.ne]

theorem fixed_out (d : Bool) (hi : w.out i) (h : ℕ) :
    fixed p (w.D d) (w.v d) i h = fixed p w.A w.u i h := by
  cases d
  · rfl
  have he (j : Fin n) : J (w.D true) i j h = J w.A i (w.τ j) h := by
    have hh := w.τlt hi j
    rw [w.τo hi] at hh
    have hn : w.τ j = i ↔ j = i := by
      conv => lhs; rhs; rw [← w.τo hi]
      exact w.τ.injective.eq_iff
    simp [J,D,hh,hn]
  unfold fixed
  simp only [he, w.Do _ hi,w.vo _ hi]
  rw [← Equiv.sum_comp w.τ (fun j ↦ if J w.A i j h then 1 else (0 : ℕ)),
      ← Equiv.prod_comp w.τ (fun j ↦ if J w.A i j h then p.g * w.u j else 1)]
  rfl

def number (h : ℕ) : ℕ := ∑ j ∈ w.extSet, if J w.A w.a j h then 1 else 0
def pref (h : ℕ) : ℂ := ∏ j ∈ w.extSet, if J w.A w.a j h then p.g * w.u j else 1

private theorem coreJ (d : Bool) (hi : i = w.a ∨ i = w.b) (hj : w.out j) (h : ℕ) :
    J (w.D d) i j h = J w.A w.a j h := by
  have hl : i < j ↔ w.a < j := by
    have := w.sides hj
    have := w.adj
    omega
  have hn : j ≠ i := by rcases hi with rfl|rfl; exact hj.1; exact hj.2
  simp [J, w.Do _ hj,hl,hn,hj.1]

theorem fixed_in (d : Bool) (hi : i = w.a ∨ i = w.b) (h : ℕ) (hx : h ≤ w.e+2) :
    fixed p (w.D d) (w.v d) i h =
      (if i = w.b ∧ w.D d w.a < h ∧ (h - w.D d w.a) % 2 = 1 then p.g * w.v d w.a else 1) *
      w.pref p h *
      (let r := (if i = w.b ∧ w.D d w.a < h ∧ (h - w.D d w.a) % 2 = 1 then 1 else 0) +
        w.number h
       if h ≤ w.D d i then U p r else V p r (w.v d i)) := by
  have ha : J (w.D d) i w.a h = decide (i = w.b ∧ w.D d w.a < h ∧ (h - w.D d w.a) % 2 = 1) := by
    rcases hi with rfl|rfl <;> simp [J,w.lt.not_gt,w.ne]
  have hb : J (w.D d) i w.b h = false := by
    have hh : ¬ w.D d w.b + 2 < h := by rw [Db]; split <;> omega
    rcases hi with rfl|rfl <;> simp [J,w.lt,hh,-Db]
  have hp : (∏ j ∈ w.extSet, if J (w.D d) i j h then p.g * w.v d j else 1) = w.pref p h := by
    apply prod_congr rfl
    intro j hj
    simp only [w.coreJ d hi (w.ext_mem.mp hj),w.vo d (w.ext_mem.mp hj)]
  have hr : (∑ j ∈ w.extSet, if J (w.D d) i j h then 1 else 0) = w.number h := by
    apply sum_congr rfl
    intro j hj
    simp only [w.coreJ d hi (w.ext_mem.mp hj)]
  unfold fixed
  rw [w.sum2,w.prod2, hp,hr, ha,hb]
  simp

def anchor (h : ℕ) : ℂ :=
  if h = 0 then 1 - p.q⁻¹ else if h ≤ w.e then w.pref p h * U p (w.number h)
  else if h = w.e+1 then 1 else w.pref p h * V p (w.number h) (w.u w.a)

def basePoint (c : Config n) (t : ℕ) (i : Fin n) : ℂ :=
  if c.s i = i ∧ ¬ w.out i then w.anchor p (c.x t i) else point p w.A w.u c t i

def top (d : Bool) (i : Fin n) : ℂ :=
  if i = w.a then w.pref p (w.e+1) *
    (if d then V p (w.number (w.e+1)) (w.u w.b) else U p (w.number (w.e+1)))
  else if d then p.g * w.u w.b * w.pref p (w.e+1) * U p (1 + w.number (w.e+1))
  else w.pref p (w.e+1) * V p (w.number (w.e+1)) (w.u w.b)

def coeff (d : Bool) (c : Config n) (t : ℕ) (i : Fin n) :=
  if ¬ w.out i ∧ w.kind c t i = stay then w.top p d i else 1

theorem point_eq (d : Bool) (h : Admissible (w.D d) t c) (i : Fin n) :
    point p (w.D d) (w.v d) c t i = w.basePoint p c t i * w.coeff p d c t i := by
  by_cases ho : w.out i
  · simp [basePoint,coeff,ho,point,w.fixed_out p d ho]
  by_cases hs : c.s i = i
  case neg => simp [basePoint,coeff,kind,hs,point]; split_ifs <;> simp
  have hi : i = w.a ∨ i = w.b := by have := w.tri i; tauto
  have hx := h.bound i
  have hle : c.x t i ≤ w.e+2 := by
    rcases hi with rfl|rfl
    · rw [Da] at hx; split at hx <;> omega
    · rw [Db] at hx; split at hx <;> omega
  simp only [basePoint,coeff,hs,ho,point,not_false_eq_true,and_self,ite_true,true_and]
  rw [w.fixed_in p d hi _ hle]
  by_cases hz : c.x t i = 0
  · simp [hz,anchor,kind]
  by_cases hc : c.x t i ≤ w.e
  · have ha : ¬ w.D d w.a < c.x t i := by rw [Da]; split <;> omega
    have he : c.x t i ≤ w.D d i := by
      rcases hi with rfl|rfl
      · rw [Da]; split <;> omega
      · rw [Db]; split <;> omega
    simp [anchor,hz,kind,hc,ha,he,-Da]
  rcases eq_or_lt_of_le hle with he|he
  · rcases hi with rfl|rfl <;> cases d <;> simp [he] at hx <;>
      simp [anchor,he,kind,w.ne]
  · have heq : c.x t i = w.e+1 := by omega
    rcases hi with rfl|rfl <;> cases d <;>
      simp [heq,hs,kind,top,anchor,w.ne,w.ne.symm]

end RamifiedSiegelSeries.Insertion.Swap.Window

module

public import RamifiedSiegelSeries.InsertionDifference

/-! # Exchanging two consecutive entries at the maximum
The common domain uses the larger bound at both positions. At the critical
depth, the partner can lie to the left, be the point itself, or lie to the
right. These three possibilities have different boundary contributions.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap
open Finset

structure Window (n : ℕ) where
  a : Fin n
  b : Fin n
  e : ℕ
  A : Fin n → ℕ
  u : Fin n → ℂ
  adj : a.val + 1 = b.val
  ha : A a = e+1
  hb : A b = e
  hm : ∀ i, A i ≤ e+1

-- No executable constructor index is needed for this finite case distinction.
set_option genCtorIdx false in
inductive Kind where
  | cold | back | stay | go | peak

def Kind.ctorIdx (k : Kind) : ℕ := Kind.casesOn (motive := fun _ ↦ ℕ) k 0 1 2 3 4

deriving instance DecidableEq for Kind

namespace Window
open Kind
variable {n : ℕ} (w : Window n) {t : ℕ} {c : Config n} {i j : Fin n}

theorem lt : w.a < w.b := by have := w.adj; omega
theorem ne : w.a ≠ w.b := w.lt.ne

def out (i : Fin n) := i ≠ w.a ∧ i ≠ w.b
instance (i : Fin n) : Decidable (w.out i) := by unfold out; infer_instance

theorem tri (i : Fin n) : i = w.a ∨ i = w.b ∨ w.out i := by unfold out; tauto
theorem sides (hi : w.out i) : i < w.a ∨ w.b < i := by
  have := w.adj
  unfold out at hi
  omega

def τ := Equiv.swap w.a w.b
@[simp] theorem τa : w.τ w.a = w.b := Equiv.swap_apply_left _ _
@[simp] theorem τb : w.τ w.b = w.a := Equiv.swap_apply_right _ _
@[simp] theorem ττ (i : Fin n) : w.τ (w.τ i) = i := Equiv.swap_apply_self _ _ _
theorem τo (hi : w.out i) : w.τ i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
theorem τlt (hi : w.out i) (j : Fin n) : w.τ i < w.τ j ↔ i < j := by
  rw [w.τo hi]
  rcases w.tri j with rfl|rfl|hj
  · rw [τa]; have := w.adj; unfold out at hi; omega
  · rw [τb]; have := w.adj; unfold out at hi; omega
  · rw [w.τo hj]

theorem ltτ (i : Fin n) (hj : w.out j) : w.τ i < w.τ j ↔ i < j := by
  rw [← not_le, ← not_le (a := j), le_iff_eq_or_lt, le_iff_eq_or_lt, w.τ.injective.eq_iff,
    w.τlt hj]

def H (i : Fin n) := if i = w.b then w.e+1 else w.A i
@[simp] theorem Ha : w.H w.a = w.e+1 := by simp [H,w.ne,w.ha]
@[simp] theorem Hb : w.H w.b = w.e+1 := by simp [H]
theorem Ho (hi : w.out i) : w.H i = w.A i := ite_eq_right hi.2
theorem Hm (i : Fin n) : w.H i ≤ w.e+1 := by unfold H; split <;> simp [w.hm]
theorem Hτ (i : Fin n) : w.H (w.τ i) = w.H i := by
  rcases w.tri i with rfl|rfl|h <;> simp [*, w.τo]

def conj (c : Config n) : Config n := ⟨w.τ ∘ c.s ∘ w.τ, c.b ∘ w.τ⟩
@[simp] theorem cs (c : Config n) (i : Fin n) : (w.conj c).s (w.τ i) = w.τ (c.s i) := by
  simp [conj]
@[simp] theorem cb (c : Config n) (i : Fin n) : (w.conj c).b (w.τ i) = c.b i := by simp [conj]
@[simp] theorem cx (c : Config n) (t : ℕ) (i : Fin n) :
    (w.conj c).x t (w.τ i) = c.x t i := by simp [Config.x]
@[simp] theorem cc (c : Config n) : w.conj (w.conj c) = c := by
  ext i <;> simp [conj]

theorem xle (h : Admissible w.H t c) (i : Fin n) : c.x t i ≤ w.e+2 :=
  (h.bound i).trans (Nat.succ_le_succ (w.Hm i))

theorem cn (h : Admissible w.H t c) : Admissible w.H t (w.conj c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [conj,h.invol _]
  · intro i; simp [conj,h.stable]
  · exact (Equiv.sum_comp w.τ (fun i ↦ if c.b i < t then 1 else 0)).trans h.tail
  · intro i hi l hl
    obtain ⟨j,hj⟩ := h.packed (w.τ i) hi l hl
    exact ⟨w.τ j, by simpa⟩
  · intro i
    obtain ⟨i,rfl⟩ := w.τ.surjective i
    simpa [Hτ] using (show (w.conj c).x t (w.τ i) ≤ w.H (w.τ i)+1 by
      rw [cx,Hτ]; exact h.bound _)
  · intro i
    obtain ⟨i,rfl⟩ := w.τ.surjective i
    rw [cs,cx,Hτ]
    intro hi
    rcases w.tri i with rfl|rfl|ho
    · rw [Ha]
      by_contra! hbad
      rw [(at_maximum h w.Hm _ (show c.x t w.a = w.e+2 by have := w.xle h w.a; omega)).2] at hi
      exact lt_irrefl _ hi
    · rw [Hb]
      by_contra! hbad
      rw [(at_maximum h w.Hm _ (show c.x t w.b = w.e+2 by have := w.xle h w.b; omega)).2] at hi
      exact lt_irrefl _ hi
    · exact h.strict i ((w.τlt ho _).mp hi)

def kind (c : Config n) (t : ℕ) (i : Fin n) : Kind :=
  if c.x t i ≤ w.e then cold else if w.e+1 < c.x t i then peak
  else if c.s i = i then stay else if i < c.s i then go else back

theorem kind_conj (hi : w.out (c.s i) ∨ c.s i = i) :
    w.kind (w.conj c) t (w.τ i) = w.kind c t i := by
  simp only [kind,cx,cs,w.τ.injective.eq_iff]
  rcases hi with ho|he
  · simp only [w.ltτ _ ho]
  · rw [he]; simp

theorem st (h : Admissible w.H t c) (i : Fin n) : c.x t (c.s i) = c.x t i := by
  simp [Config.x,h.stable]

def special (c : Config n) (t : ℕ) := c.x t w.a = w.e+1 ∧ c.x t w.b = w.e+1 ∧
  ((c.s w.a = w.a ∧ c.s w.b = w.b) ∨ (c.s w.a = w.b ∧ c.s w.b = w.a))

def flip (c : Config n) : Config n := ⟨fun i ↦ if w.out i then c.s i else w.τ (c.s i), c.b⟩
@[simp] theorem fa (c : Config n) : (w.flip c).s w.a = w.τ (c.s w.a) := by simp [flip,out]
@[simp] theorem fb (c : Config n) : (w.flip c).s w.b = w.τ (c.s w.b) := by simp [flip,out]
theorem fo (c : Config n) (hi : w.out i) : (w.flip c).s i = c.s i := ite_eq_left hi
@[simp] theorem fx (c : Config n) (t : ℕ) (i : Fin n) : (w.flip c).x t i = c.x t i := rfl
@[simp] theorem ff (c : Config n) : w.flip (w.flip c) = c := by
  ext i
  · rcases w.tri i with rfl|rfl|h <;> simp [*,fo]
  · rfl

theorem fs (hs : w.special c t) : w.special (w.flip c) t := by
  obtain ⟨h,k,⟨l,m⟩|⟨l,m⟩⟩ := hs <;> simp [special,h,k,l,m]

theorem nos (h : Admissible w.H t c) (hs : w.special c t) (hi : w.out i) : w.out (c.s i) := by
  have := h.invol i
  unfold out at *
  unfold special at hs
  grind

theorem fn (h : Admissible w.H t c) (hs : w.special c t) :
    Admissible w.H t (w.flip c) := by
  have he : c.b w.a = c.b w.b := by
    have ha := hs.1
    have hb := hs.2.1
    unfold Config.x at *
    omega
  refine ⟨?_, ?_, h.tail,h.packed,h.bound,?_⟩
  · intro i
    rcases w.tri i with rfl|rfl|ho
    · rcases hs.2.2 with ⟨l,m⟩|⟨l,m⟩ <;> simp [l,m]
    · rcases hs.2.2 with ⟨l,m⟩|⟨l,m⟩ <;> simp [l,m]
    · rw [fo _ _ ho,fo _ _ (w.nos h hs ho),h.invol]
  · intro i
    change c.b _ = c.b i
    rcases w.tri i with rfl|rfl|ho
    · rcases hs.2.2 with ⟨l,m⟩|⟨l,m⟩ <;> simp [l,he]
    · rcases hs.2.2 with ⟨l,m⟩|⟨l,m⟩ <;> simp [m,he]
    · rw [fo _ _ ho,h.stable]
  · intro i
    rcases w.tri i with rfl|rfl|ho
    · simp [hs.1]
    · simp [hs.2.1]
    · rw [fo _ _ ho]; exact h.strict _
end Window
end RamifiedSiegelSeries.Insertion.Swap

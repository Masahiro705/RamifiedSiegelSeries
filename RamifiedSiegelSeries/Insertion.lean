module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset

/-!
# Partitions with a distinguished last index

The depth coordinates of §4 of the insertion note. The blocks are the nonempty
fibres of `b` in decreasing order. Labels `0,...,k-1`, with no gaps, encode
the nonnegative tail (in reverse). Label `t+d` is the block at depth `d+1`.
Thus a tie inserts into an existing block, with no multiplicity factor.
-/

variable {m t a d : ℕ}

def extend {α : Type} (f : Fin m → α) (z : α) : Fin (m+1) → α :=
  Fin.lastCases z f

@[simp] theorem extend_last {α : Type} (f : Fin m → α) (z : α) :
    extend f z (Fin.last m) = z := Fin.lastCases_last
@[simp] theorem extend_old {α : Type} (f : Fin m → α) (z : α) (i : Fin m) :
    extend f z i.castSucc = f i := Fin.lastCases_castSucc i

@[ext] structure Config (m : ℕ) where
  s : Fin m → Fin m
  b : Fin m → ℕ

def Config.x (c : Config m) (t : ℕ) (i : Fin m) : ℕ := c.b i + 1 - t

structure Admissible (A : Fin m → ℕ) (t : ℕ) (c : Config m) : Prop where
  invol : Function.Involutive c.s
  stable : ∀ i, c.b (c.s i) = c.b i
  tail : (∑ i, if c.b i < t then 1 else 0) = t
  packed : ∀ i, c.b i < t → ∀ l < c.b i, ∃ j, c.b j = l
  bound : ∀ i, c.x t i ≤ A i + 1
  strict : ∀ i, i < c.s i → c.x t i ≤ A i

variable {A : Fin m → ℕ} {c : Config m}

theorem finite_configs (A : Fin m → ℕ) (t : ℕ) :
    {c | Admissible A t c}.Finite := by
  apply Set.finite_coe_iff.mp
  let code : {c // Admissible A t c} → (Fin m → Fin m) × (∀ i, Fin (t + A i + 1)) :=
    fun C ↦ (C.val.s, fun i ↦ ⟨C.val.b i, by
      have h := C.property.bound i
      unfold Config.x at h
      omega⟩)
  refine Finite.of_injective code fun v w h ↦ Subtype.ext ?_
  apply Config.ext
  · exact congrArg Prod.fst h
  · exact funext fun i ↦ congrArg Fin.val (congrFun (congrArg Prod.snd h) i)

def domain (A : Fin m → ℕ) (t : ℕ) : Finset (Config m) :=
  (finite_configs A t).toFinset

@[simp] theorem mem_domain : c ∈ domain A t ↔ Admissible A t c :=
  Set.Finite.mem_toFinset (finite_configs A t)

/-- A fixed point in a block of depth `d+1`, creating the block only if absent. -/
def ins (c : Config m) (t d : ℕ) : Config (m+1) :=
  ⟨extend (fun i ↦ (c.s i).castSucc) (Fin.last m), extend c.b (t+d)⟩

@[simp] theorem ins_s_last :
    (ins c t d).s (Fin.last m) = Fin.last m := extend_last _ _
@[simp] theorem ins_s_old (i : Fin m) :
    (ins c t d).s i.castSucc = (c.s i).castSucc := extend_old _ _ _
@[simp] theorem ins_b_last :
    (ins c t d).b (Fin.last m) = t+d := extend_last _ _
@[simp] theorem ins_b_old (i : Fin m) :
    (ins c t d).b i.castSucc = c.b i := extend_old _ _ _
@[simp] theorem ins_x_last :
    (ins c t d).x t (Fin.last m) = d+1 := by simp only [Config.x, ins_b_last]; omega
@[simp] theorem ins_x_old (i : Fin m) :
    (ins c t d).x t i.castSucc = c.x t i := by simp [Config.x]

theorem ins_injective (t d : ℕ) : Function.Injective (fun c : Config m ↦ ins c t d) := by
  intro c c' h
  apply Config.ext <;> funext i
  · simpa using congrArg (fun C ↦ C.s i.castSucc) h
  · simpa using congrArg (fun C ↦ C.b i.castSucc) h

theorem admissible_ins (hd : d ≤ a) :
    Admissible (extend A a) t (ins c t d) ↔ Admissible A t c := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · simpa using h.invol i.castSucc
    · simpa using h.stable i.castSucc
    · have ht := h.tail
      rw [Fin.sum_univ_castSucc] at ht
      simpa using ht
    · intro i hi l hl
      obtain ⟨j, hj⟩ := h.packed i.castSucc (by simpa) l (by simpa)
      cases j using Fin.lastCases with
      | last => rw [ins_b_last] at hj; omega
      | cast j => exact ⟨j, by simpa using hj⟩
    · simpa using h.bound i.castSucc
    · simpa using h.strict i.castSucc (by simpa)
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · cases i using Fin.lastCases <;> simp [h.invol _]
    · cases i using Fin.lastCases <;> simp [h.stable]
    · rw [Fin.sum_univ_castSucc]
      simpa using h.tail
    · intro i
      cases i using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [ins_b_old]
        intro hi l hl
        obtain ⟨j, hj⟩ := h.packed i hi l hl
        exact ⟨j.castSucc, by simpa⟩
    · cases i using Fin.lastCases <;> simp [h.bound, hd]
    · cases i using Fin.lastCases <;> simp
      exact h.strict _

/-- Deletion is forced, including when the leading block has other elements. -/
theorem delete_last {C : Config (m+1)} (h : Admissible (extend A a) t C)
    (hs : C.s (Fin.last m) = Fin.last m) (hx : C.x t (Fin.last m) = d+1) :
    ∃ c, Admissible A t c ∧ ins c t d = C := by
  have hl : ∀ i : Fin m, (C.s i.castSucc).val < m := by
    intro i
    have hn : C.s i.castSucc ≠ Fin.last m := by
      intro he
      exact (Fin.castSucc_lt_last i).ne (h.invol.injective (he.trans hs.symm))
    have := Fin.le_last (C.s i.castSucc)
    exact lt_of_le_of_ne this (fun he ↦ hn (Fin.ext he))
  let c : Config m := ⟨fun i ↦ (C.s i.castSucc).castLT (hl i), fun i ↦ C.b i.castSucc⟩
  have he : ins c t d = C := by
    apply Config.ext <;> funext i <;> cases i using Fin.lastCases
    · exact ins_s_last.trans hs.symm
    · exact (ins_s_old _).trans rfl
    · rw [ins_b_last]
      unfold Config.x at hx
      omega
    · exact ins_b_old _
  have hd : d ≤ a := by simpa [hx] using h.bound (Fin.last m)
  exact ⟨c, (admissible_ins hd).mp (he.symm ▸ h : Admissible (extend A a) t (ins c t d)), he⟩

/-- An entire top layer at a tied maximum consists of fixed points of maximum exponent. -/
theorem at_maximum (h : Admissible A t c) (hA : ∀ i, A i ≤ a)
    (i : Fin m) (hi : c.x t i = a+1) : A i = a ∧ c.s i = i := by
  have hx := h.bound i
  have ha := hA i
  refine ⟨by omega, ?_⟩
  rcases lt_trichotomy i (c.s i) with hl|he|hg
  · have := h.strict i hl
    omega
  · exact he.symm
  · have := h.strict (c.s i) (by rwa [h.invol])
    have hk : c.x t (c.s i) = c.x t i := by simp [Config.x, h.stable]
    have := hA (c.s i)
    omega

end RamifiedSiegelSeries.Insertion

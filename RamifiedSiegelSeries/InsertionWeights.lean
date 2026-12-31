module

public import RamifiedSiegelSeries.Insertion

/-!
# The finite sum in depth coordinates

Here `z = √q`, `pi = χ(π)⁻¹`, `T = q^(-s)`, `u i = χ(-αᵢ)`, and `g` is the
normalized Gauss sum. The fixed point factor is the two-case expression
in §3 after the square-class average, including `g` and the diagonal part
of ρ. Equivalently it is the product of the common factor and U or V of §7.
Nonnegative fixed points are included row by row, leaving `tailWeight`
for the geometric series alone. All operations are finite and algebraic.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset

structure Params where
  z : ℂ
  pi : ℂ
  T : ℂ
  g : ℂ

variable (p : Params) {m t a d : ℕ}
variable (A : Fin m → ℕ) (u : Fin m → ℂ)

def Params.q (p : Params) : ℂ := p.z ^ 2

def U (r : ℕ) : ℂ := if r % 2 = 1 then 1 - p.q⁻¹ else 0
def L (v : ℂ) : ℂ := p.z⁻¹ * p.g * v
def V (r : ℕ) (v : ℂ) : ℂ := if r % 2 = 1 then -p.q⁻¹ else L p v

def J (i j : Fin m) (h : ℕ) : Bool := decide (
  j ≠ i ∧ A j + (if i < j then 2 else 0) < h ∧ (h - A j) % 2 = 1)

def fixed (i : Fin m) (h : ℕ) : ℂ :=
  let r : ℕ := ∑ j, if J A i j h then 1 else 0
  (∏ j, if J A i j h then p.g * u j else 1) *
    (if h ≤ A i then U p r else V p r (u i))

def Q (n : ℕ) : ℕ := n * (n+1) / 2

def tailFactor (c : Config m) (l : ℕ) : ℂ :=
  if ∃ i, c.b i = l then
    (p.q ^ Q (∑ i, if c.b i ≤ l then 1 else 0) - 1)⁻¹
  else 1

def tailWeight (c : Config m) (t : ℕ) : ℂ :=
  p.q ^ Q t * ∏ l ∈ range t, tailFactor p c l

/-- Φ−τ on the pair j < i, followed by −θ. For positive depths the
indicator for τ has been absorbed in `max`, as at the end of §4. -/
def pair (c : Config m) (t : ℕ) (i j : Fin m) : ℂ :=
  if j < i then
    p.q ^ max (c.x t i) (c.x t j - 1) *
    (if c.b i < c.b j ∧ c.b j < t then p.q⁻¹ else 1) *
    (if c.b i = c.b j ∧ i < c.s j ∧ c.s i < c.s j then p.q⁻¹ else 1)
  else 1

/-- The (i,j) part of ρ, omitting only the fixed-point diagonal. -/
def rho (c : Config m) (t : ℕ) (i j : Fin m) : ℂ :=
  if i = j ∧ c.s i = i then 1 else
    p.z⁻¹ ^ (c.x t i - (A j + (if i < j then 1 else 0) + (if c.s i < j then 1 else 0)))

def point (c : Config m) (t : ℕ) (i : Fin m) : ℂ :=
  if c.s i = i then
    if c.x t i = 0 then 1 - p.q⁻¹ else fixed p A u i (c.x t i)
  else
    (if i < c.s i then (1 - p.q⁻¹) * p.q⁻¹ else 1) *
    (if c.x t i = 0 then 1 else p.g)

def row (c : Config m) (t : ℕ) (i : Fin m) : ℂ :=
  (p.pi * p.T * p.q) ^ c.x t i * point p A u c t i *
    ∏ j, pair p c t i j * rho p A c t i j

def weight (c : Config m) (t : ℕ) : ℂ :=
  tailWeight p c t * ∏ i, row p A u c t i

def series (t : ℕ) : ℂ := ∑ c ∈ domain A t, weight p A u c t

/-- The parity count and `P_h` of (1.1), for h at least the maximum exponent. -/
def r (h : ℕ) : ℕ := ∑ i, if (h - A i) % 2 = 1 then 1 else 0

def P (h : ℕ) : ℂ :=
  (p.pi * p.T) ^ h * p.z ^ ((∑ i, A i) + h * (m+2)) *
    ∏ i, if (h - A i) % 2 = 1 then p.g * u i else 1

variable {A} {c : Config m} (v : ℂ)

theorem tail_ins : tailWeight p (ins c t d) t = tailWeight p c t := by
  unfold tailWeight
  congr 1
  apply prod_congr rfl
  intro l hl
  replace hl := mem_range.mp hl
  have he : (∃ i, (ins c t d).b i = l) ↔ ∃ i, c.b i = l := by
    constructor
    · rintro ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => rw [ins_b_last] at hi; omega
      | cast i => exact ⟨i, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.castSucc, by simpa⟩
  unfold tailFactor
  rw [Fin.sum_univ_castSucc]
  simp [he, show ¬ t+d ≤ l by omega]

theorem fixed_old (i : Fin m) (h : ℕ) (hh : h ≤ a + 2) :
    fixed p (extend A a) (extend u v) i.castSucc h = fixed p A u i h := by
  have hc (j : Fin m) : J (extend A a) i.castSucc j.castSucc h ↔ J A i j h := by
    simp [J]
  have hn : ¬ J (extend A a) i.castSucc (Fin.last m) h := by
    simp [J, Fin.castSucc_lt_last, not_lt.mpr hh]
  unfold fixed
  rw [Fin.sum_univ_castSucc]
  simp [Fin.prod_univ_castSucc, hc, hn]

private theorem point_old (hc : Admissible A t c) (hA : ∀ i, A i ≤ a+1) (i : Fin m) :
    point p (extend A a) (extend u v) (ins c t d) t i.castSucc = point p A u c t i := by
  have hh := (hc.bound i).trans (Nat.succ_le_succ (hA i))
  simp [point, fixed_old p u v i _ hh]

private theorem rho_old (hc : Admissible A t c) (hA : ∀ i, A i ≤ a+1) (i : Fin m) :
    rho p (extend A a) (ins c t d) t i.castSucc (Fin.last m) = 1 := by
  have hh := (hc.bound i).trans (Nat.succ_le_succ (hA i))
  simp [rho, Fin.castSucc_lt_last, (Fin.castSucc_lt_last i).ne, Nat.sub_eq_zero_of_le hh]

theorem row_old (hc : Admissible A t c) (hA : ∀ i, A i ≤ a+1) (i : Fin m) :
    row p (extend A a) (extend u v) (ins c t d) t i.castSucc = row p A u c t i := by
  unfold row
  rw [Fin.prod_univ_castSucc, point_old p u v hc hA, rho_old p hc hA]
  simp [pair, rho, (Fin.castSucc_lt_last i).not_gt]

private theorem fixed_last (hA : ∀ i, A i ≤ d+1) :
    fixed p (extend A a) (extend u v) (Fin.last m) (d+1) =
      (∏ i, if (d+1 - A i) % 2 = 1 then p.g * u i else 1) *
      (if d+1 ≤ a then U p (r A (d+1)) else V p (r A (d+1)) v) := by
  have hc (j : Fin m) :
      J (extend A a) (Fin.last m) j.castSucc (d+1) ↔ (d+1 - A j) % 2 = 1 := by
    simp [J, (Fin.castSucc_lt_last j).ne, (Fin.castSucc_lt_last j).not_gt]
    have := hA j
    omega
  have hn : ¬ J (extend A a) (Fin.last m) (Fin.last m) (d+1) := by simp [J]
  unfold fixed
  rw [Fin.sum_univ_castSucc]
  simp [Fin.prod_univ_castSucc, hn, hc, r]

private theorem pair_last (hz : p.z ≠ 0) (hc : Admissible A t c)
    (hA : ∀ i, A i ≤ d+1) (j : Fin m) :
    pair p (ins c t d) t (Fin.last m) j.castSucc *
      rho p (extend A a) (ins c t d) t (Fin.last m) j.castSucc =
        p.z ^ (A j + (d+1)) := by
  have hh := hA j
  have hb := hc.bound j
  have he : ¬ (t + d < c.b j ∧ c.b j < t) := by omega
  simp only [pair, rho, Fin.castSucc_lt_last, ite_true, ins_x_last, ins_x_old, ins_s_last,
    ins_s_old, ins_b_last, ins_b_old, he, (Fin.castSucc_lt_last _).not_gt,
    (Fin.castSucc_lt_last _).ne', false_and, and_false, ite_false, mul_one, extend_old,
    add_zero, max_eq_left (show c.x t j - 1 ≤ d+1 by omega)]
  rw [Params.q, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz), ← pow_add]
  congr 1
  omega

theorem row_last (hz : p.z ≠ 0) (hc : Admissible A t c) (hA : ∀ i, A i ≤ d+1) :
    row p (extend A a) (extend u v) (ins c t d) t (Fin.last m) =
      P p A u (d+1) * (if d+1 ≤ a then U p (r A (d+1)) else V p (r A (d+1)) v) := by
  unfold row
  rw [Fin.prod_univ_castSucc, ins_x_last]
  have hd : pair p (ins c t d) t (Fin.last m) (Fin.last m) *
      rho p (extend A a) (ins c t d) t (Fin.last m) (Fin.last m) = 1 := by simp [pair, rho]
  rw [hd, mul_one, prod_congr rfl (fun j _ ↦ pair_last p hz hc hA j), prod_pow_eq_pow_sum,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [point, ins_s_last, ins_x_last, ite_true, Nat.succ_ne_zero, ite_false,
    fixed_last p u v hA, P, Params.q]
  rw [mul_pow (_ * _) (p.z ^ 2), ← pow_mul,
    show (∑ i, A i) + (d+1) * (m+2) = 2 * (d+1) + ((∑ i, A i) + m * (d+1)) by ring,
    pow_add p.z (2 * (d+1))]
  ring

/-- Insertion changes every weight by the same factor, including zero weights.
The bounds allow one deeper old block, needed in the one-step formula. -/
theorem weight_ins (hz : p.z ≠ 0) (hc : Admissible A t c)
    (hA : ∀ i, A i ≤ d+1) (hd : d ≤ a) :
    weight p (extend A a) (extend u v) (ins c t d) t =
      P p A u (d+1) * (if d+1 ≤ a then U p (r A (d+1)) else V p (r A (d+1)) v) *
        weight p A u c t := by
  have hl (i : Fin m) := (hA i).trans (Nat.succ_le_succ hd)
  unfold weight
  rw [tail_ins, Fin.prod_univ_castSucc, row_last p u v hz hc hA,
    prod_congr rfl (fun i _ ↦ row_old p u v hc hl i)]
  ring

end RamifiedSiegelSeries.Insertion

module

public import RamifiedSiegelSeries.GlobalSharpLowerFrame
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq

/-!
# Independent prime families on the big cell

For each prime p we use the (p−1)pⁿ symmetric matrices B = a v vᵀ mod p
with a nonzero and v₀ = 1. The corresponding rational graphs B/p give
distinct oriented lattice points of degree n+1, with all minors O(p).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SharpLower
open Matrix Comparison

abbrev Parameters (n : ℕ) (p : Nat.Primes) := Fin (p.val-1) × (Fin n → Fin p.val)
abbrev Family (n : ℕ) := Σ p : Nat.Primes, Parameters n p

variable {n : ℕ} {p : Nat.Primes}

def coeff (x : Parameters n p) := x.1.val + 1

theorem coeff_lt (x : Parameters n p) : coeff x < p.val := by
  unfold coeff
  have := x.1.isLt
  omega

def vec (x : Parameters n p) : Fin (n+1) → ℕ :=
  Fin.cons 1 (fun i => (x.2 i).val)

def graph (x : Parameters n p) : Sq (n+1) :=
  Matrix.of (fun i j => ((coeff x * vec x i * vec x j % p.val : ℕ) : ℤ))

theorem graph_zero (x : Parameters n p) : graph x 0 0 = coeff x := by
  simp only [graph, of_apply, vec, Fin.cons_zero, mul_one, Nat.mod_eq_of_lt (coeff_lt x)]

theorem graph_injective : Function.Injective (graph (n:=n) (p:=p)) := by
  intro x y hxy
  have he : coeff x = coeff y := by
    apply Nat.cast_injective (R := ℤ)
    rw [← graph_zero, ← graph_zero, hxy]
  apply Prod.ext
  · exact Fin.ext (Nat.succ.inj he)
  · funext i
    have hc : p.val.Coprime (coeff x) := p.property.coprime_iff_not_dvd.mpr
      fun h => (coeff_lt x).not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
    have hm : coeff x * (x.2 i).val ≡ coeff x * (y.2 i).val [MOD p.val] := by
      have h := congrArg (fun M => M 0 i.succ) hxy
      apply Nat.cast_injective (R := ℤ)
      simpa only [graph, of_apply, vec, Fin.cons_zero, Fin.cons_succ, mul_one, he] using h
    have hk := Nat.ModEq.cancel_left_of_coprime hc hm
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (x.2 i).isLt,
      Nat.mod_eq_of_lt (y.2 i).isLt] using hk)

def denom (x : Parameters n p) : Sq (n+1) :=
  updateCol (1 : Sq (n+1)) 0 (Fin.cons (p.val : ℤ) (fun i => -((x.2 i).val : ℤ)))

theorem denom_det (x : Parameters n p) : (denom x).det = p.val := by
  rw [denom, ← cramer_apply, cramer_one]
  simp

theorem denom_dvd (x : Parameters n p) (i j : Fin (n+1)) :
    (p.val : ℤ) ∣ (denom x * graph x) i j := by
  cases i using Fin.cases with
  | zero =>
    simp [denom,Matrix.mul_apply,Fin.sum_univ_succ,Ne.symm (Fin.succ_ne_zero _)]
  | succ k =>
    have he : (denom x * graph x) k.succ j =
        graph x k.succ j - (x.2 k).val * graph x 0 j := by
      simp [denom,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
        ite_mul, sub_eq_neg_add]
    rw [he, ← Int.modEq_iff_dvd]
    have hg (i : Fin (n+1)) :
        graph x i j ≡ (↑(coeff x) * ↑(vec x i) * ↑(vec x j)) [ZMOD p.val] := by
      simp only [graph, of_apply, Int.natCast_emod, Int.natCast_mul]
      exact Int.mod_modEq _ _
    apply ((hg 0).mul_left (↑(x.2 k).val)).trans
    apply Int.ModEq.trans _ (hg k.succ).symm
    apply congrArg (· % (p.val : ℤ))
    simp [vec]
    ring

theorem exists_tuple (x : Parameters n p) :
    ∃ v : oriented (n+1), v.val Sum.inl = (p.val : ℤ) ∧
      (∀ i j, v.val (replaced i j) = graph x i j) ∧
      ∀ u, |v.val u| ≤ permCount (n+1) * (p.val : ℤ) := by
  choose D hD using denom_dvd x
  refine realize p (denom x) (Matrix.of D) (graph x) (denom_det x) ?_ ?_ ?_ ?_ ?_
  · exact Matrix.ext hD
  · ext i j
    simp only [transpose_apply, graph, of_apply]
    rw [mul_right_comm]
  · intro i j
    unfold graph
    rw [of_apply, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.mod_lt _ p.property.pos).le
  · rw [graph_zero]
    exact_mod_cast Nat.succ_pos _
  · rw [graph_zero]
    exact_mod_cast coeff_lt x

def tuple (x : Family n) : oriented (n+1) := (exists_tuple x.2).choose

theorem tuple_injective : Function.Injective (tuple (n := n)) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  have hx := (exists_tuple x).choose_spec
  have hy := (exists_tuple y).choose_spec
  change (exists_tuple x).choose = (exists_tuple y).choose at h
  have hpq : p = q := by
    apply Subtype.ext
    apply Nat.cast_injective (R := ℤ)
    rw [← hx.1, ← hy.1, h]
  subst q
  have hxy : x = y := by
    apply graph_injective
    ext i j
    rw [← hx.2.1, ← hy.2.1, h]
  rw [hxy]

theorem tuple_bound (x : Family n) (u : Choice (n+1)) :
    |(tuple x).val u| ≤ permCount (n+1) * (x.1.val : ℤ) :=
  (exists_tuple x.2).choose_spec.2.2 u

end RamifiedSiegelSeries.Spherical.SharpLower

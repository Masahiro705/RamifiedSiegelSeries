module

public import RamifiedSiegelSeries.ThetaVariance

/-!
# Uniformly bounded generating sets

Every parity class meets a fixed ball. Descent on the integral norm
shows that the ball generates, and the Gaussian sum at i bounds the
number of its points uniformly.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Finset
open scoped Classical Real

variable {k : ℕ} (L : EvenUnimodular k)

theorem norm_nonneg (x : RationalSpace k) : 0 ≤ rationalPair x x :=
  sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem pair_add_left (x y z : RationalSpace k) :
    rationalPair (x+y) z = rationalPair x z + rationalPair y z := by
  simp [rationalPair,add_mul,sum_add_distrib]

theorem pair_add_right (x y z : RationalSpace k) :
    rationalPair x (y+z) = rationalPair x y + rationalPair x z := by
  simp [rationalPair,mul_add,sum_add_distrib]

theorem pair_comm (x y : RationalSpace k) : rationalPair x y = rationalPair y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_bound {B : ℕ} {x y : RationalSpace k}
    (hx : rationalPair x x ≤ B) (hy : rationalPair y y ≤ B) :
    -(B:ℚ) ≤ rationalPair x y ∧ rationalPair x y ≤ B := by
  have hp := norm_nonneg (x+y)
  have hn := norm_nonneg (x-y)
  have he := parallelogram x y
  simp only [pair_add_left,pair_add_right,pair_comm y x] at hp he
  constructor <;> linarith

theorem norm_nat (x : L.points) : ∃ n : ℕ, rationalPair x.val x.val = n := by
  obtain ⟨m,hm⟩ := (L.dual _).mp x.property _ x.property
  have h : (0:ℤ) ≤ m := by exact_mod_cast (norm_nonneg _).trans hm.le
  exact ⟨m.toNat,by rw [hm,← Int.cast_natCast,Int.toNat_of_nonneg h]⟩

def ShortReps (B : ℕ) : Prop :=
  ∀ x : L.points, ∃ u v : L.points, rationalPair u.val u.val ≤ B ∧ v+v = x-u

theorem short_induction {B : ℕ} (h : L.ShortReps B) (P : L.points → Prop)
    (small : ∀ u ∈ L.ball B, P u)
    (add : ∀ x y, P x → P y → P (x+y)) (x : L.points) : P x := by
  obtain ⟨n,hn⟩ := L.norm_nat x
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hx : rationalPair x.val x.val ≤ B
    · exact small x hx
    obtain ⟨u,v,hu,hv⟩ := h x
    obtain ⟨m,hm⟩ := L.norm_nat v
    have hv' : x.val-u.val = v.val+v.val := congrArg Subtype.val hv.symm
    have he := parallelogram x.val u.val
    rw [hv',pair_add_left v.val,pair_add_right v.val] at he
    have hmn : (m:ℚ) < n := by linarith [norm_nonneg (x.val+u.val)]
    have hp := ih m (by exact_mod_cast hmn) v hm
    simpa only [hv,sub_add_cancel] using add _ _ (add v v hp hp) (small u hu)

include L in
theorem exists_ball_bound (hk : k = 4 ∨ k = 8) (B : ℕ) :
    ∃ N : ℕ, ∀ D : EvenUnimodular k, Nat.card (D.ball B) ≤ N := by
  let a := Real.exp (-π*(B:ℝ))
  have ha : 0 < a := Real.exp_pos _
  obtain ⟨N,hN⟩ := exists_nat_gt (L.total 1 / a)
  refine ⟨N,fun D => ?_⟩
  let _ := (D.finite_ball B).fintype
  have hb (x : D.ball B) : a ≤ gauss 1 x.val.val := by
    rw [gauss,mul_one]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
    exact_mod_cast (show rationalPair x.val.val x.val.val ≤ B from x.property)
  have h : (Fintype.card (D.ball B) : ℝ) * a ≤ L.total 1 := by
    rw [L.total_same D hk one_pos]
    have hh := Summable.tsum_subtype_le (fun x : D.points => gauss 1 x.val)
      (D.ball B) (fun _ => (gauss_pos _ _).le) (D.gauss_summable one_pos)
    rw [tsum_fintype] at hh
    exact le_trans (by simpa using sum_le_sum (s := univ) (fun i _ => hb i)) hh
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast ((le_div_iff₀ ha).mpr h).trans hN.le

structure Generators (B N : ℕ) where
  short : L.ShortReps B
  vec : Fin N → L.points
  bound : ∀ i, rationalPair (vec i).val (vec i).val ≤ B
  covers : ∀ x ∈ L.ball B, ∃ i, vec i = x

include L in
theorem exists_generators (hk : k = 4 ∨ k = 8) :
    ∃ B N : ℕ, ∀ D : EvenUnimodular k, Nonempty (D.Generators B N) := by
  obtain ⟨B,hB⟩ := L.exists_short_reps hk
  obtain ⟨N,hN⟩ := L.exists_ball_bound hk B
  refine ⟨B,N,fun D => ?_⟩
  let _ := (D.finite_ball B).fintype
  have : Nonempty (D.ball B) := ⟨0,by simp [ball,rationalPair]⟩
  have hcard : Fintype.card (D.ball B) ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hN D
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let g := Function.invFun f
  refine ⟨hB D,fun i => (g i).val,fun i => (g i).property,?_⟩
  intro x hx
  let v : D.ball B := ⟨x,hx⟩
  exact ⟨f v,congrArg Subtype.val (Function.leftInverse_invFun f.injective v)⟩

end RamifiedSiegelSeries.Elliptic.EvenUnimodular

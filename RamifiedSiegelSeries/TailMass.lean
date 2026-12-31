module

public import RamifiedSiegelSeries.TailAlgebra
public import RamifiedSiegelSeries.TailFactor
public import Mathlib.Analysis.Complex.Basic

/-!
# Total mass of the nonnegative tail

We sum first over the positions of the highest label, then over its
involutions and the smaller tail. The nonempty block sum cancels
the first geometric denominator.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset
open scoped Classical ComplexOrder

namespace TailSplit

variable {n : ℕ} (S : Finset (Fin n))

theorem fibre_sum (hn : S.Nonempty) (f : Config n → ℂ) :
    ∑ c ∈ dom n with upper c = S, f c =
      ∑ s : Fin S.card → Fin S.card with Function.Involutive s,
        ∑ d ∈ dom Sᶜ.card, f (assemble S s d) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun x _ => assemble S x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s,d⟩ hx
    obtain ⟨hs,hd⟩ := mem_product.mp hx
    exact mem_filter.mpr ⟨assemble_mem S s d hn (mem_filter.mp hs).2 hd, upper_assemble S s d hn⟩
  · rintro ⟨s,d⟩ _ ⟨s',d'⟩ _ he
    obtain ⟨ha,hb⟩ := assemble_inj S s d he
    exact Prod.ext ha hb
  · intro c hc
    obtain ⟨hc,hS⟩ := mem_filter.mp hc
    obtain ⟨s,d,hs,hd,he⟩ := assemble_surj S hn hc hS
    exact ⟨(s,d),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,hd⟩,he⟩

theorem sum_upper (hn : 0 < n) (f : Config n → ℂ) :
    ∑ c ∈ dom n, f c =
      ∑ S : Finset (Fin n) with S.Nonempty, ∑ c ∈ dom n with upper c = S, f c := by
  rw [← sum_fiberwise (dom n) upper]
  symm
  apply sum_subset (filter_subset _ _)
  intro S hS he
  apply sum_eq_zero
  intro c hc
  have eq := (mem_filter.mp hc).2
  exact (he (mem_filter.mpr ⟨hS,eq ▸ upper_ne hn c⟩)).elim

variable (p : Params)

theorem fibre_weight (hn : S.Nonempty) (hq : p.q ≠ 0)
    (ih : series p (fun _ : Fin Sᶜ.card => 0) (fun _ => 0) Sᶜ.card = 1) :
    (∑ c ∈ dom n with upper c = S, weight p (fun _ => 0) (fun _ => 0) c n) =
      (p.q^Q n * (p.q^Q n - 1)⁻¹) *
        (cross S p.q⁻¹ * (p.q⁻¹)^Q (n-S.card) * blockMass p.q⁻¹ S.card) := by
  rw [fibre_sum S hn, blockMass, mul_sum, mul_sum]
  apply sum_congr rfl
  intro s hs
  have hs := (mem_filter.mp hs).2
  change (∑ d ∈ dom Sᶜ.card, weight p (fun _ => 0) (fun _ => 0) d Sᶜ.card) = 1 at ih
  conv_rhs =>
    rw [← mul_one (_ * _)]
    arg 2
    rw [← ih]
  rw [mul_sum]
  exact sum_congr rfl fun d hd => weight_assemble p S s d hn hs hd hq

theorem empty_mass : series p (fun _ : Fin 0 => 0) (fun _ => 0) 0 = 1 := by
  let e : Config 0 := ⟨id,fun _ => 0⟩
  have he : e ∈ dom 0 := by
    apply mem_domain.mpr
    constructor <;> first | intro i; exact Fin.elim0 i | simp
  have hem : dom 0 = {e} := by
    ext d
    have hd : d = e := by apply Config.ext <;> funext i <;> exact Fin.elim0 i
    rw [hd]
    exact iff_of_true he (mem_singleton_self _)
  unfold series
  unfold dom at hem
  rw [hem, sum_singleton]
  simp [weight, tailWeight, Q]

theorem cancel (hn : 0 < n) (hq : 1 < p.q) :
    p.q^Q n * (p.q^Q n - 1)⁻¹ * (1-(p.q⁻¹)^Q n) = 1 := by
  have hpos : Q n ≠ 0 := by
    have : 1 * 2 ≤ n * (n+1) := Nat.mul_le_mul hn (by omega)
    unfold Q
    omega
  have he := one_lt_pow₀ hq hpos
  rw [inv_pow, mul_right_comm, mul_sub, mul_one,
    mul_inv_cancel₀ (zero_lt_one.trans he).ne', mul_inv_cancel₀ (sub_ne_zero.mpr he.ne')]

end TailSplit

open TailSplit

/-- The whole nonnegative tail has mass one for every rank. -/
theorem tail_mass (p : Params) (hq : 1 < p.q) (t : ℕ) :
    series p (fun _ : Fin t => 0) (fun _ => 0) t = 1 := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact empty_mass p
    have hn := Nat.pos_of_ne_zero hn
    change (∑ c ∈ dom n, weight p (fun _ => 0) (fun _ => 0) c n) = 1
    rw [sum_upper hn, ← cancel p hn hq, ← tail_block_mass, mul_sum]
    apply sum_congr rfl
    intro S hS
    have hs := (mem_filter.mp hS).2
    exact fibre_weight S p hs (zero_lt_one.trans hq).ne' (ih _ (complement_lt S hs))

end RamifiedSiegelSeries.Insertion

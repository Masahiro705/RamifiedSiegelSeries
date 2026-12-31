module

public import RamifiedSiegelSeries.GenusFrame
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-! # Integral pairings and completion at all finite places -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Finset
open scoped Classical

variable {k : ℕ} (D : AddSubgroup (RationalSpace k))

namespace PadicSpan

theorem global_integral (q : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], (q : ℚ_[p]) ∈ PadicInt.subring p) :
    ∃ n : ℤ, q = n := by
  refine ⟨q.num,?_⟩
  by_cases hd : q.den = 1
  · simpa [hd] using q.mul_den_eq_num
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  let : Fact p.Prime := ⟨hp⟩
  have hq : ‖(q:ℚ_[p])‖ ≤ 1 := h p
  rw [Padic.eq_padicNorm] at hq
  have hq' : padicNorm p q ≤ 1 := by exact_mod_cast hq
  have hlt := (padicNorm.nat_lt_one_iff (p := p) q.den).mpr hpd
  have hn : padicNorm p q.num < 1 := by
    rw [← Rat.mul_den_eq_num,padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) hq').trans_lt hlt
  have hpn := Int.natCast_dvd.mp ((padicNorm.int_lt_one_iff q.num).mp hn)
  exact False.elim (hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hpn hpd))

variable (p : ℕ) [Fact p.Prime]

abbrev Space (k : ℕ) (p : ℕ) [Fact p.Prime] := Fin (2*k) → ℚ_[p]

def embed (x : RationalSpace k) : Space k p := fun i => x i

theorem embed_dot (x y : RationalSpace k) :
    embed p x ⬝ᵥ embed p y = (rationalPair x y : ℚ_[p]) := by
  simp [embed,dotProduct,rationalPair]

def span : Submodule ℤ_[p] (Space k p) :=
  Submodule.span ℤ_[p] {v | ∃ x ∈ D, embed p x = v}

theorem embed_mem {x} (hx : x ∈ D) : embed p x ∈ span D p :=
  Submodule.subset_span ⟨_,hx,rfl⟩

theorem integral_of_rat (q : ℚ) (h : ∃ n : ℤ, q = n) :
    (q:ℚ_[p]) ∈ PadicInt.subring p := by
  obtain ⟨n,rfl⟩ := h
  rw [Rat.cast_intCast]
  exact (PadicInt.coe_intCast (p := p) n) ▸ (show ((n:ℤ_[p]):ℚ_[p]) ∈ PadicInt.subring p from (n:ℤ_[p]).property)

theorem dot_mem (y : Space k p)
    (h : ∀ x ∈ D, embed p x ⬝ᵥ y ∈ PadicInt.subring p) {v} (hv : v ∈ span D p) :
    v ⬝ᵥ y ∈ PadicInt.subring p := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,hx,rfl⟩ := hu
    exact h x hx
  | zero => simp
  | add u v _ _ hu hv => rw [add_dotProduct]; exact (PadicInt.subring p).add_mem hu hv
  | smul a v _ hv =>
    rw [smul_dotProduct,Algebra.smul_def,PadicInt.algebraMap_apply]
    exact (PadicInt.subring p).mul_mem a.property hv

theorem dot_integral (h : Integral D) {u v} (hu : u ∈ span D p) (hv : v ∈ span D p) :
    u ⬝ᵥ v ∈ PadicInt.subring p := by
  refine dot_mem D p v ?_ hu
  intro x hx
  rw [dotProduct_comm]
  refine dot_mem D p _ ?_ hv
  intro y hy
  rw [embed_dot]
  exact integral_of_rat _ _ (h _ hy _ hx)

variable (L : EvenUnimodular k)

theorem dot_even {v} (hv : v ∈ span L.points p) :
    v ⬝ᵥ v / 2 ∈ PadicInt.subring p := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨n,hn⟩ := L.even x hx
    rw [embed_dot,hn,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast,
      mul_div_cancel_left₀ _ (by norm_num)]
    exact (PadicInt.coe_intCast (p := p) n) ▸ (show ((n:ℤ_[p]):ℚ_[p]) ∈ PadicInt.subring p from (n:ℤ_[p]).property)
  | zero => simp
  | add u v hu hv eu ev =>
    rw [show (u+v) ⬝ᵥ (u+v) / 2 = u ⬝ᵥ u / 2 + v ⬝ᵥ v / 2 + u ⬝ᵥ v by
      rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]; ring]
    exact (PadicInt.subring p).add_mem ((PadicInt.subring p).add_mem eu ev)
      (dot_integral _ p L.data.integral hu hv)
  | smul a v _ hv =>
    rw [smul_dotProduct,dotProduct_smul,Algebra.smul_def,Algebra.smul_def,
      PadicInt.algebraMap_apply,mul_div_assoc,mul_div_assoc]
    exact (PadicInt.subring p).mul_mem a.property ((PadicInt.subring p).mul_mem a.property hv)

theorem selfdual (y : Space k p) (h : ∀ u ∈ span L.points p, u ⬝ᵥ y ∈ PadicInt.subring p) :
    y ∈ span L.points p := by
  let F := L.data
  let c (i : Fin (Module.finrank ℤ L.points)) : ℤ_[p] :=
    ⟨y ⬝ᵥ embed p (F.dual i),by
      rw [dotProduct_comm]
      exact h _ (embed_mem _ p (FrameData.dual_mem L i))⟩
  have he : ∑ i, c i • embed p (F.basis i).val = y := by
    funext j
    simp only [Finset.sum_apply,Algebra.smul_def]
    exact F.reconstruct y j
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => (span L.points p).smul_mem _ (embed_mem _ p (F.basis i).property)

end PadicSpan
end RamifiedSiegelSeries.Elliptic.EvenUnimodular

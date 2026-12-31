module

public import RamifiedSiegelSeries.ThetaIsometry
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# First and second moments of parity-class theta series

The map (u,v) ↦ (u+v,u-v) identifies pairs in a lattice with
ordered pairs in the same coset modulo twice that lattice.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Finset
open scoped Classical

variable {k : ℕ} (L : EvenUnimodular k)

def scaled (x : L.points) (i : Fin (2*k)) := (L.coord_int x.val x.property i).choose

theorem scaled_eq (x : L.points) (i : Fin (2*k)) :
    (L.scaled x i : ℚ) = L.denom * x.val i :=
  (L.coord_int x.val x.property i).choose_spec.symm

def scaledMap : L.points →ₗ[ℤ] (Fin (2*k) → ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := L.scaled
    map_zero' := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simp [scaled_eq]
    map_add' := by
      intro x y
      funext i
      apply Int.cast_injective (α := ℚ)
      simp [scaled_eq,mul_add] }

theorem scaledMap_inj : Function.Injective L.scaledMap := by
  intro x y h
  apply L.pair_ext
  intro i
  rw [pair_frame,pair_frame,← scaled_eq,← scaled_eq]
  exact congrArg Int.cast (congrFun h i)

abbrev Parity := L.points ⧸ (nsmulAddMonoidHom 2).range

theorem card_parity : 0 < Nat.card L.Parity ∧ Nat.card L.Parity ≤ 2^(2*k) := by
  let : Module.Finite ℤ L.points := Module.Finite.of_injective _ L.scaledMap_inj
  have hr := LinearMap.finrank_le_finrank_of_injective L.scaledMap_inj
  rw [Module.finrank_pi,Fintype.card_fin] at hr
  unfold Parity
  rw [← AddSubgroup.index_eq_card,AddSubgroup.index_range_nsmul]
  exact ⟨by positivity,pow_le_pow_right₀ (by decide) hr⟩

instance fintype_parity : Fintype L.Parity := by
  letI := Nat.finite_of_card_ne_zero L.card_parity.1.ne'
  exact Fintype.ofFinite _

def parity (x : L.points) : L.Parity := x

theorem parity_eq (x y : L.points) : L.parity x = L.parity y ↔ ∃ v, v+v = x-y := by
  simp only [parity,QuotientAddGroup.eq_iff_sub_mem,AddMonoidHom.mem_range,
    nsmulAddMonoidHom_apply,two_smul]

abbrev Fiber (c : L.Parity) := {x // L.parity x = c}

abbrev Pairs := Σ c : L.Parity, L.Fiber c × L.Fiber c

def doubleMap (p : L.points × L.points) : L.Pairs :=
  ⟨L.parity (p.1+p.2),⟨p.1+p.2,rfl⟩,
    ⟨p.1-p.2,(L.parity_eq _ _).mpr ⟨-p.2,by abel⟩⟩⟩

private theorem pairs_ext {p q : L.Pairs}
    (hx : p.2.1.val = q.2.1.val) (hy : p.2.2.val = q.2.2.val) : p = q := by
  rcases p with ⟨c,⟨x,hx'⟩,⟨y,hy'⟩⟩
  rcases q with ⟨d,⟨u,hu⟩,⟨v,hv⟩⟩
  change x = u at hx
  change y = v at hy
  subst u v c d
  rfl

theorem doubleMap_bijective : Function.Bijective L.doubleMap := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ he
    have h₁ : x+y = u+v := congrArg (fun p : L.Pairs => p.2.1.val) he
    have h₂ : x-y = u-v := congrArg (fun p : L.Pairs => p.2.2.val) he
    have ht : Function.Injective (fun a : L.points => a+a) := by
      intro a b h
      apply Subtype.ext
      funext i
      have hh := congrArg (fun x : L.points => x.val i) h
      change a.val i + a.val i = b.val i + b.val i at hh
      linarith
    have hx := ht (a₁ := x) (a₂ := u) (by change x+x = u+u; linear_combination (norm := abel) h₁ + h₂)
    subst u
    rw [add_left_cancel h₁]
  rintro ⟨c,⟨x,hx⟩,⟨y,hy⟩⟩
  subst c
  obtain ⟨v,hv⟩ := (L.parity_eq x y).mp hy.symm
  refine ⟨(x-v,v),?_⟩
  apply L.pairs_ext
  · exact sub_add_cancel _ _
  change x-v-v = y
  linear_combination (norm := abel) -hv

def part (t : ℝ) (c : L.Parity) := ∑' x : L.Fiber c, gauss t x.val.val

def total (t : ℝ) := ∑' x : L.points, gauss t x.val

theorem sum_part {t : ℝ} (ht : 0 < t) : ∑ c, L.part t c = L.total t := by
  let e := Equiv.sigmaFiberEquiv L.parity
  have h := ((L.gauss_summable ht).comp_injective e.injective).tsum_sigma
  rw [tsum_fintype (β := L.Parity)] at h
  rw [total,← e.tsum_eq]
  exact h.symm

theorem parallelogram (x y : RationalSpace k) :
    rationalPair (x+y) (x+y) + rationalPair (x-y) (x-y) =
      2*rationalPair x x + 2*rationalPair y y := by
  simp only [rationalPair,Pi.add_apply,Pi.sub_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem gauss_double (t : ℝ) (x y : RationalSpace k) :
    gauss t (x+y) * gauss t (x-y) = gauss (2*t) x * gauss (2*t) y := by
  simp only [gauss,← Real.exp_add]
  congr 1
  have h := congrArg (Rat.cast : ℚ → ℝ) (parallelogram x y)
  push_cast at h
  linear_combination -Real.pi*t*h

theorem sum_sq_part {t : ℝ} (ht : 0 < t) : ∑ c, L.part t c ^ 2 = L.total (2*t) ^ 2 := by
  let e := Equiv.ofBijective _ L.doubleMap_bijective
  let f (p : L.Pairs) := gauss t p.2.1.val.val * gauss t p.2.2.val.val
  have he (p : L.points × L.points) : f (e p) = gauss (2*t) p.1.val * gauss (2*t) p.2.val :=
    gauss_double t _ _
  have h := L.gauss_summable (show 0 < 2*t by positivity)
  have hs := h.mul_of_nonneg h (fun x => (gauss_pos _ _).le) (fun x => (gauss_pos _ _).le)
  have hf : Summable f := e.summable_iff.mp (hs.congr (fun p => (he p).symm))
  rw [total,sq,h.tsum_mul_tsum h hs,← show (∑' p, f (e p)) = _ from tsum_congr he,e.tsum_eq,
    hf.tsum_sigma,tsum_fintype]
  refine sum_congr rfl fun c _ => ?_
  have hc := (L.gauss_summable ht).subtype (fun x => L.parity x = c)
  rw [part,sq]
  exact hc.tsum_mul_tsum hc (hc.mul_of_nonneg hc
    (fun _ => (gauss_pos _ _).le) (fun _ => (gauss_pos _ _).le))

end RamifiedSiegelSeries.Elliptic.EvenUnimodular

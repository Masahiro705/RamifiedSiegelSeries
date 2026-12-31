module

public import RamifiedSiegelSeries.HasseSymbol
public import RamifiedSiegelSeries.PadicEquation
public import Mathlib.NumberTheory.Padics.Hensel

/-!
# The Hilbert conic over an odd p-adic field

The Hilbert condition is the existence of a nonzero point of the
homogeneous conic. For units on both lines one finds a point modulo p
and lifts a square root of the represented value. With one ramified
line a primitive point forces the other line to be a square modulo p.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Local Local.PadicModel

variable {K : Type*} [Field K] {a b t : K}

def Soluble (a b : K) : Prop :=
  ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a*x^2 + b*y^2 = z^2

theorem soluble_comm (a b : K) : Soluble a b ↔ Soluble b a := by
  constructor <;> rintro ⟨x,y,z,h,he⟩ <;> exact ⟨y,x,z,by tauto,by rw [add_comm,he]⟩

theorem soluble_square (ht : t ≠ 0) (a b : K) : Soluble (t^2*a) b ↔ Soluble a b := by
  constructor
  · rintro ⟨x,y,z,h,he⟩
    exact ⟨t*x,y,z,by simpa [ht] using h,by linear_combination he⟩
  rintro ⟨x,y,z,h,he⟩
  exact ⟨x/t,y,z,by simpa [ht] using h,by field_simp; linear_combination he⟩

theorem soluble_change (hb : b ≠ 0) (a : K) : Soluble a b ↔ Soluble (-(a*b)) b := by
  constructor
  · rintro ⟨x,y,z,h,he⟩
    exact ⟨x,z,b*y,by simp [hb]; tauto,by linear_combination -b * he⟩
  rintro ⟨x,y,z,h,he⟩
  exact ⟨x,z/b,y,by simp [hb]; tauto,by field_simp; linear_combination -he⟩

theorem soluble_parity (a b : K) (ht : t ≠ 0) (r s : ℕ) :
    Soluble (t^r * a) (t^s * b) ↔ Soluble (t^(r%2)*a) (t^(s%2)*b) := by
  have hh (n : ℕ) (u : K) : t^n*u = (t^(n/2))^2 * (t^(n%2)*u) := by
    rw [← mul_assoc,← pow_mul,← pow_add,show n/2*2+n%2=n by omega]
  rw [hh r,soluble_square (pow_ne_zero _ ht),soluble_comm,hh s,
    soluble_square (pow_ne_zero _ ht),soluble_comm]

variable {p : ℕ} [Fact p.Prime]

private theorem maximal {x y z : ℚ_[p]} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ t : ℚ_[p], t ≠ 0 ∧ ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ ‖z‖ ≤ ‖t‖ ∧ (t=x ∨ t=y ∨ t=z) := by
  have ht : ∃ t : ℚ_[p], ‖x‖ ≤ ‖t‖ ∧ ‖y‖ ≤ ‖t‖ ∧ ‖z‖ ≤ ‖t‖ ∧ (t=x ∨ t=y ∨ t=z) := by
    rcases le_total ‖x‖ ‖y‖ with hxy|hyx
    · rcases le_total ‖y‖ ‖z‖ with hyz|hzy
      · exact ⟨z,hxy.trans hyz,hyz,le_rfl,by tauto⟩
      exact ⟨y,hxy,le_rfl,hzy,by tauto⟩
    rcases le_total ‖x‖ ‖z‖ with hxz|hzx
    · exact ⟨z,hxz,hyx.trans hxz,le_rfl,by tauto⟩
    exact ⟨x,le_rfl,hyx,hzx,by tauto⟩
  obtain ⟨t,hx,hy,hz,he⟩ := ht
  refine ⟨t,?_,hx,hy,hz,he⟩
  rintro rfl
  simp at hx hy hz
  exact h.elim (· hx) fun h' => h'.elim (· hy) (· hz)

theorem primitive {u v : ℤ_[p]} (h : Soluble (u : ℚ_[p]) (v : ℚ_[p])) :
    ∃ x y z : ℤ_[p], (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧ u*x^2 + v*y^2 = z^2 := by
  obtain ⟨x,y,z,hh,he⟩ := h
  obtain ⟨t,ht,hx,hy,hz,hmax⟩ := maximal hh
  let scale (w : ℚ_[p]) (hw : ‖w‖ ≤ ‖t‖) : ℤ_[p] :=
    ⟨w/t,by change ‖w/t‖ ≤ 1; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr hw⟩
  have hs (w : ℚ_[p]) (hw : ‖w‖ ≤ ‖t‖) (h : t=w) : IsUnit (scale w hw) := by
    rw [PadicInt.isUnit_iff,PadicInt.norm_def]
    change ‖w/t‖ = 1
    rw [← h,div_self ht,norm_one]
  refine ⟨scale x hx,scale y hy,scale z hz,hmax.imp (hs x hx) (Or.imp (hs y hy) (hs z hz)),?_⟩
  apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
  rw [map_add,map_mul,map_mul,map_pow,map_pow,map_pow]
  change (u : ℚ_[p])*(x/t)^2 + (v : ℚ_[p])*(y/t)^2 = (z/t)^2
  field_simp
  exact he

abbrev red (p : ℕ) [Fact p.Prime] := residue (p : ℤ_[p]) 1

theorem red_zero (x : ℤ_[p]) : red p x = 0 ↔ (p:ℤ_[p]) ∣ x := by
  rw [red,residue_zero_iff,pow_one]

theorem red_unit (x : ℤ_[p]) : red p x ≠ 0 ↔ IsUnit x :=
  ⟨unit_of_first_ne PadicInt.irreducible_p,first_ne_of_unit PadicInt.irreducible_p⟩

open Polynomial in
theorem lift_square (h2 : p ≠ 2) {x r : ℤ_[p]} (hr : IsUnit r)
    (hx : red p x = (red p r)^2) : ∃ z : ℤ_[p], z^2 = x := by
  let f := X^2 - C x
  have hu : IsUnit ((aeval r) (derivative f)) := by
    simpa [f,derivative_X_pow,one_add_one_eq_two] using (two_unit p h2).mul hr
  have hf : ‖(aeval r) f‖ < ‖(aeval r) (derivative f)‖^2 := by
    rw [PadicInt.isUnit_iff.mp hu,one_pow,PadicInt.norm_lt_one_iff_dvd,← red_zero]
    simp [f,hx]
  obtain ⟨z,hz,_⟩ := hensels_lemma hf
  exact ⟨z,by simpa [f,sub_eq_zero] using hz⟩

open Polynomial in
theorem soluble_units (h2 : p ≠ 2) {u v : ℤ_[p]} (hu : IsUnit u) (hv : IsUnit v) :
    Soluble (u : ℚ_[p]) (v : ℚ_[p]) := by
  let : (Ideal.span {(p:ℤ_[p])^1}).IsMaximal := by
    rw [pow_one,← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  let : Field (Level (p:ℤ_[p]) 1) := Ideal.Quotient.field _
  let := Fintype.ofFinite (Level (p:ℤ_[p]) 1)
  have hcard : Fintype.card (Level (p:ℤ_[p]) 1)%2=1 := by
    rw [← Nat.card_eq_fintype_card,residue_card]
    exact ((Fact.out : p.Prime).eq_two_or_odd.resolve_left h2)
  let f := C (red p u) * X^2
  let g := C (red p v) * X^2 - 1
  have hf : f.degree = 2 := by rw [degree_C_mul ((red_unit _).mpr hu),degree_X_pow]; norm_num
  have hg : g.degree = 2 := by
    rw [degree_sub_eq_left_of_degree_lt,degree_C_mul ((red_unit _).mpr hv),degree_X_pow]
    · norm_num
    rw [degree_one,degree_C_mul ((red_unit _).mpr hv),degree_X_pow]
    norm_num
  obtain ⟨x,y,hxy⟩ := FiniteField.exists_root_sum_quadratic hf hg hcard
  obtain ⟨x,rfl⟩ := residue_surjective (p:ℤ_[p]) 1 x
  obtain ⟨y,rfl⟩ := residue_surjective (p:ℤ_[p]) 1 y
  have he : red p (u*x^2+v*y^2) = 1 := by
    simpa [f,g,red,← add_sub_assoc,sub_eq_zero] using hxy
  obtain ⟨z,hz⟩ := lift_square h2 isUnit_one (by simpa using he :
      red p (u*x^2+v*y^2) = (red p 1)^2)
  have hn : z ≠ 0 := by rintro rfl; rw [← hz] at he; simp at he
  refine ⟨x,y,z,Or.inr (Or.inr (PadicInt.coe_ne_zero.mpr hn)),?_⟩
  simpa using congrArg (algebraMap ℤ_[p] ℚ_[p]) hz.symm

end RamifiedSiegelSeries.Hasse

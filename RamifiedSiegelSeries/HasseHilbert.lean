module

public import RamifiedSiegelSeries.HasseConic
public import RamifiedSiegelSeries.QuadraticExists

/-!
# Computing the conic Hilbert symbol

The four choices of valuation parity are reduced to the unit case and
the case of exactly one ramified line. This identifies the expression
in the Hasse invariant with a sign defined independently by a conic
over the p-adic field.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Local Local.PadicModel
open scoped Classical

def conicSign {K : Type*} [Field K] (a b : K) : ℂ := if Soluble a b then 1 else -1

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ} {u v : ℤ_[p]}

theorem red_square (hω : TameQuadratic (p:ℤ_[p]) ω) (hv : IsUnit v) (he : ω v = 1) :
    ∃ y : ℤ_[p], IsUnit y ∧ red p v = red p y ^ 2 := by
  let : (Ideal.span {(p:ℤ_[p])^1}).IsMaximal := by
    rw [pow_one,← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  let : Field (Level (p:ℤ_[p]) 1) := Ideal.Quotient.field _
  let := Fintype.ofFinite (Level (p:ℤ_[p]) 1)
  have hp : Irreducible (p:ℤ_[p]) := PadicInt.irreducible_p
  let K := Level (p:ℤ_[p]) 1
  let χ := tameResidue (p:ℤ_[p]) ω
  have hs (x : K) (hx : x ≠ 0) (hq : quadraticChar K x = 1) : χ x = 1 := by
    obtain ⟨b,rfl⟩ := (quadraticChar_one_iff_isSquare hx).mp hq
    obtain ⟨b,rfl⟩ := residue_surjective (p:ℤ_[p]) 1 b
    unfold χ
    rw [hω.residue_mul hp,hω.residue_apply hp (unit_of_first_ne hp (left_ne_zero_of_mul hx)),
      ← sq,hω.2.2.1 _ (unit_of_first_ne hp (left_ne_zero_of_mul hx))]
  have hn := (red_unit _).mpr hv
  have hh : quadraticChar K (red p v) = 1 := by
    by_contra h
    obtain ⟨a,ha,ha'⟩ := hω.2.2.2
    have h1 : χ (red p a) ≠ 1 := by unfold χ; rw [red,hω.residue_apply hp ha]; exact ha'
    have h2 : quadraticChar K (red p a) = -1 :=
      (quadraticChar_eq_neg_one_iff_not_one ((red_unit _).mpr ha)).mpr
        (mt (hs _ ((red_unit _).mpr ha)) h1)
    have h3 := (quadraticChar_eq_neg_one_iff_not_one hn).mpr h
    have h4 := hs _ (mul_ne_zero hn ((red_unit _).mpr ha)) (by rw [map_mul,h2,h3]; norm_num)
    have h5 : χ (red p v) = 1 := hω.residue_apply hp hv |>.trans he
    rw [show χ (red p v * red p a) = χ (red p v) * χ (red p a) from
      hω.residue_mul hp _ _,h5,one_mul] at h4
    exact h1 h4
  obtain ⟨b,hb⟩ := (quadraticChar_one_iff_isSquare hn).mp hh
  obtain ⟨b,rfl⟩ := residue_surjective (p:ℤ_[p]) 1 b
  exact ⟨b,(red_unit _).mp (left_ne_zero_of_mul (hb ▸ hn)),by rw [sq]; exact hb⟩

theorem mixed_unit (hu : IsUnit u) (hv : IsUnit v)
    (hω : TameQuadratic (p:ℤ_[p]) ω) (h : Soluble ((p:ℚ_[p])*u) (v:ℚ_[p])) :
    ω v = 1 := by
  have hp : Irreducible (p:ℤ_[p]) := PadicInt.irreducible_p
  let : (Ideal.span {(p:ℤ_[p])^1}).IsMaximal := by
    rw [pow_one,← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  let : Field (Level (p:ℤ_[p]) 1) := Ideal.Quotient.field _
  obtain ⟨x,y,z,hh,he⟩ := primitive (u := (p:ℤ_[p])*u) (v := v) h
  have hr : red p v * (red p y)^2 = (red p z)^2 := by
    have h0 : red p (p:ℤ_[p]) = 0 := (red_zero _).mpr dvd_rfl
    simpa only [map_add,map_mul,map_pow,h0,zero_mul,zero_add] using congrArg (red p) he
  have hy : IsUnit y := by
    by_contra hny
    have hzy : red p y = 0 := not_ne_iff.mp (mt (red_unit _).mp hny)
    have hzz : red p z = 0 := by
      rw [hzy,zero_pow (by decide : 2 ≠ 0),mul_zero] at hr
      exact eq_zero_of_pow_eq_zero hr.symm
    have hnz : ¬ IsUnit z := fun hz => (red_unit _).mpr hz hzz
    have hx := hh.resolve_right (not_or.mpr ⟨hny,hnz⟩)
    obtain ⟨y',hy'⟩ := (red_zero _).mp hzy
    obtain ⟨z',hz'⟩ := (red_zero _).mp hzz
    have hd : (p:ℤ_[p]) ∣ u*x^2 := by
      refine ⟨z'^2-v*y'^2,mul_left_cancel₀ hp.ne_zero ?_⟩
      rw [hy',hz'] at he
      linear_combination he
    exact hp.not_isUnit (isUnit_of_dvd_unit hd (hu.mul (hx.pow 2)))
  have hz : IsUnit z := by
    apply (red_unit _).mp
    exact fun h0 => mul_ne_zero ((red_unit _).mpr hv) (pow_ne_zero 2 ((red_unit _).mpr hy))
      (by rw [hr,h0]; simp)
  have hf := congrArg (tameResidue (p:ℤ_[p]) ω) hr
  simp only [red,sq,hω.residue_mul hp,hω.residue_apply hp hv,hω.residue_apply hp hy,
    hω.residue_apply hp hz] at hf
  rw [← sq,← sq,hω.2.2.1 _ hy,hω.2.2.1 _ hz,mul_one] at hf
  exact hf

theorem mixed_iff (h2 : p ≠ 2) (hu : IsUnit u) (hv : IsUnit v)
    (hω : TameQuadratic (p:ℤ_[p]) ω) :
    Soluble ((p:ℚ_[p])*u) (v:ℚ_[p]) ↔ ω v = 1 := by
  refine ⟨mixed_unit hu hv hω,fun h => ?_⟩
  obtain ⟨y,hy,he⟩ := red_square hω hv h
  obtain ⟨z,hz⟩ := lift_square h2 hy he
  exact ⟨0,1,z,by simp,by simp [← PadicInt.coe_pow,hz]⟩

theorem hilbert_iff (h2 : p ≠ 2) (hu : IsUnit u) (hv : IsUnit v)
    (hω : TameQuadratic (p:ℤ_[p]) ω) (r s : ℕ) :
    Soluble ((p:ℚ_[p])^r*u) ((p:ℚ_[p])^s*v) ↔ hilbert (ω (-1)) r (ω u) s (ω v) = 1 := by
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [soluble_parity _ _ hp,hilbert]
  rcases (show r%2=0 ∨ r%2=1 by omega) with hr|hr <;>
    rcases (show s%2=0 ∨ s%2=1 by omega) with hs|hs <;> simp only [hr,hs,
      pow_zero,pow_one,one_mul,mul_one,mul_zero]
  · exact iff_of_true (soluble_units h2 hu hv) trivial
  · rw [soluble_comm,mixed_iff h2 hv hu hω]
  · exact mixed_iff h2 hu hv hω
  have hb := mul_ne_zero hp (PadicInt.coe_ne_zero.mpr hv.ne_zero)
  rw [soluble_change hb,show -((p:ℚ_[p])*u*(p*v)) =
      (p:ℚ_[p])^2 * ((-(u*v) : ℤ_[p]) : ℚ_[p]) by push_cast; ring,
      soluble_square hp,soluble_comm,mixed_iff h2 hv (hu.mul hv).neg hω]
  simp only [PadicInt.coe_neg,PadicInt.coe_mul,← neg_one_mul ((u:ℚ_[p])*v),hω.1,mul_assoc]

theorem hilbert_conic (h2 : p ≠ 2) (hu : IsUnit u) (hv : IsUnit v)
    (hω : TameQuadratic (p:ℤ_[p]) ω) (r s : ℕ) :
    conicSign ((p:ℚ_[p])^r*u) ((p:ℚ_[p])^s*v) = hilbert (ω (-1)) r (ω u) s (ω v) := by
  have hs : hilbert (ω (-1)) r (ω u) s (ω v) ^ 2 = 1 := by
    have hk : ω (-1)^2=1 := by simpa using hω.2.2.1 _ (isUnit_one (M := ℤ_[p])).neg
    have h (x : ℂ) (hx : x^2=1) (i : ℕ) : (x^i)^2=1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hx,one_pow]
    have hx : ω u^2=1 := hω.2.2.1 _ hu
    have hy : ω v^2=1 := hω.2.2.1 _ hv
    simp only [hilbert,mul_pow,h _ hk,h _ hx,h _ hy,mul_one]
  rw [conicSign,hilbert_iff h2 hu hv hω]
  split
  · exact (by assumption : hilbert (ω (-1)) r (ω u) s (ω v) = 1).symm
  exact ((sq_eq_one_iff.mp hs).resolve_left (by assumption)).symm

end RamifiedSiegelSeries.Hasse

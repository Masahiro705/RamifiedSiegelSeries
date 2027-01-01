module

public import RamifiedSiegelSeries.GlobalPlucker
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Positive metrics on the ambient Plücker lattice -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Metric

variable {n : ℕ} {H : Matrix (Choice n) (Choice n) ℝ} {s : ℂ}

def summand (H : Matrix (Choice n) (Choice n) ℝ) (s : ℂ) (v : Vec n) : ℂ :=
  (height H v : ℂ)^(-s)

def eisenstein (H : Matrix (Choice n) (Choice n) ℝ) (s : ℂ) : ℂ :=
  ∑' v : oriented n, summand H s v.val

theorem choice_card (n : ℕ) : Fintype.card (Choice n) = (2*n)^n := by
  rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,two_mul]

def realVec (v : Vec n) : Choice n → ℝ := fun i => v i

theorem realVec_injective : Function.Injective (realVec (n := n)) := by
  intro v w h
  exact funext fun i => Int.cast_injective (congrFun h i)

@[simp] theorem realVec_zero : realVec (0 : Vec n) = 0 := by ext; simp [realVec]

theorem height_pos (hH : H.PosDef) {v : Vec n} (hv : v ≠ 0) : 0 < height H v := by
  have hx : realVec v ≠ 0 := fun he => hv (realVec_injective (he.trans realVec_zero.symm))
  simpa only [star_trivial] using! hH.dotProduct_mulVec_pos hx

theorem height_nonneg (hH : H.PosDef) (v : Vec n) : 0 ≤ height H v := by
  simpa only [star_trivial] using!
    hH.posSemidef.dotProduct_mulVec_nonneg (realVec v)

private theorem unit_mem {x : Choice n → ℝ} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : Choice n → ℝ) 1 := by
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem height_lower_bound (hH : H.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Vec n, c * ‖realVec v‖^2 ≤ height H v := by
  let q : (Choice n → ℝ) → ℝ := fun x => x ⬝ᵥ H *ᵥ x
  have hq : Continuous q := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have : Nonempty (Choice n) := ⟨Sum.inr⟩
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0 : Choice n → ℝ) 1).exists_isMinOn
    ⟨_,unit_mem (show (1 : Choice n → ℝ) ≠ 0 from one_ne_zero)⟩ hq.continuousOn
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  refine ⟨q y,by simpa [q,star_trivial] using hH.dotProduct_mulVec_pos hy0,?_⟩
  intro v
  change _ ≤ q (realVec v)
  by_cases hv : realVec v = 0
  · simp [hv,q]
  have h : q y ≤ q (‖realVec v‖⁻¹ • realVec v) := hm (unit_mem hv)
  unfold q at *
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  have hn := norm_pos_iff.mpr hv
  field_simp at h
  exact h

set_option maxHeartbeats 800000 in
theorem summable_lattice (r : ℝ) (hr : r < -(Fintype.card (Choice n) : ℝ)) :
    Summable (fun v : Vec n => ‖realVec v‖^r) := by
  let b := Pi.basisFun ℝ (Choice n)
  let L := Submodule.span ℤ (Set.range b)
  let f : Vec n → L := fun v => ⟨realVec v,by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    rw [Pi.basisFun_repr]
    exact ⟨v i,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h =>
    realVec_injective (congrArg Subtype.val h)
  have hr' : r < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L,Module.finrank_fintype_fun_eq_card]
    exact hr
  have hs := (ZLattice.summable_norm_rpow L r hr').comp_injective hi
  simpa only [Function.comp_def,Submodule.norm_coe,f] using! hs

theorem summable_height (hH : H.PosDef) {a : ℝ}
    (ha : (Fintype.card (Choice n) : ℝ)/2 < a) :
    Summable (fun v : Vec n => height H v ^ (-a)) := by
  obtain ⟨c,hc,hb⟩ := height_lower_bound hH
  have ha' : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hs := summable_lattice (n := n) ((2:ℕ)*(-a)) (by push_cast; linarith)
  refine (hs.mul_left (c^(-a))).of_nonneg_of_le
    (fun v => Real.rpow_nonneg (height_nonneg hH v) _) ?_
  intro v
  rw [Real.rpow_natCast_mul (norm_nonneg _),← Real.mul_rpow hc.le (sq_nonneg _)]
  by_cases hv : realVec v = 0
  · change (realVec v ⬝ᵥ H *ᵥ realVec v) ^ (-a) ≤ _
    simp [hv]
  have := norm_pos_iff.mpr hv
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (hb v) (neg_nonpos.mpr ha'.le)

theorem norm_summand (hH : H.PosDef) (hs : 0 < s.re) (v : Vec n) :
    ‖summand H s v‖ = height H v ^ (-s.re) := by
  by_cases hv : v = 0
  · have hn : s ≠ 0 := by intro h; simp [h] at hs
    rw [summand,show height H v = 0 by simp [hv,height],Complex.ofReal_zero,
      Complex.zero_cpow (neg_ne_zero.mpr hn),norm_zero,Real.zero_rpow (neg_ne_zero.mpr hs.ne')]
  rw [summand,Complex.norm_cpow_eq_rpow_re_of_pos (height_pos hH hv),Complex.neg_re]

theorem summable_all (hH : H.PosDef) (hs : (Fintype.card (Choice n) : ℝ)/2 < s.re) :
    Summable (summand H s) :=
  Summable.of_norm_bounded (summable_height hH hs)
    (fun v => (norm_summand hH (lt_of_le_of_lt (by positivity) hs) v).le)

end RamifiedSiegelSeries.Spherical
